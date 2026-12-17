import CashVM.WhirM2Blake3SlExec

/-!
# CashVM.WhirM2Blake3Spec

Pure mathematical specifications and compositional Hoare combinators for shipped
**`whir-m2-blake3`** (`89,161 B`, 1 tx, 11 inputs, `14,798 B` deployed bytecode:
`70 B` `R.hex` + `9,399 B` `blob1.hex` + `5,329 B` `blob2.hex`, `132` `OP_DEFINE`s).

Covers:
1. Packed-17B Goldilocks³ (`EF3 = F_p[X]/(X^3 - 7)`) arithmetic specifications
   (`m2Pack17_3`, `m2Pk17To24`, `m2AddPk`, `m2SubPk`, `m2OneMPk`, `m2MulModP`).
2. Checked zero-pad specifications across Inputs 2..10 (`m2ZeroPad`, `m2AirPadLen = 60`,
   `m2GkrPadLen = 1750`, `m2T0PadLen`, `m2T1PadLen`, `m2T2PadLen = 4288`).
3. `ROLE_HEAD` (`fn125`) BCH-2026 transaction output introspection specification
   (`m2CtxOutputSer`, `m2CtxOutputsBytes`, `m2CtxHashOutputs`).
4. Compositional verified execution combinators (`m2ExecSl`, `m2ExecCF`,
   `m2FnSpec_of_sl`, `m2FnSpec_of_cf`, `oracleSound_extend_sl`, `oracleSound_extend_cf`)
   lifting `WhirM2Blake3SlExec` directly to `FnSpec` and `OracleSound`.

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Spec

open CashVM CashVM.Hoare CashVM.HoareStep
open CashVM.WhirLayer2 CashVM.WhirD13Spec
open CashVM.WhirM2Blake3Bytes CashVM.WhirM2Blake3Decode
open CashVM.WhirM2Blake3Cert CashVM.WhirM2Blake3SlExec

/-! ## Section 1: Packed-17B Goldilocks³ (`EF3`) Mathematical Specifications -/

/-- Pack three Goldilocks limbs `(c0, c1, c2)` into one 17B/limb integer:
    `c0 + c1 * 2^136 + c2 * 2^272` (`fn67` `PACK17_3`). -/
def m2Pack17_3 (c0 c1 c2 : Int) : Int :=
  (c2 * B136 + c1) * B136 + c0

theorem m2Pack17_3_eq_pack17 (a : EF3) :
    m2Pack17_3 a.c0 a.c1 a.c2 = pack17 a := by
  unfold m2Pack17_3 pack17 B272
  rw [Int.add_mul, Int.mul_assoc]
  omega

/-- Packed-17B EF3 addition (`fn108` `ADD_PK`): `canon17 (a + b)`. -/
def m2AddPk (a b : Int) : Int := canon17 (a + b)

/-- Packed-17B EF3 subtraction (`fn107` `SUB_PK`): `canon17 (a + P_PACKED - b)`. -/
def m2SubPk (a b : Int) : Int := canon17 (a + P_PACKED - b)

/-- Packed-17B EF3 `1 - a` (`fn109` `ONE_M_PK`): `canon17 (P_PACKED + 1 - a)`. -/
def m2OneMPk (a : Int) : Int := canon17 (P_PACKED + 1 - a)

/-- Goldilocks modular multiplication (`fn69` `MUL_MOD_P`): `(a * b) % P`. -/
def m2MulModP (a b : Int) : Int := (a * b) % P

/-- Unpack a canonical 17B/limb packed EF3 integer `z` into 24-byte `LE64(c0) || LE64(c1) || LE64(c2)`
    (`fn106` `PK17_TO_24`). -/
def m2Pk17To24 (z : Int) : Option ByteArray :=
  match padScriptNum (encodeScriptNum z) 51 with
  | none => none
  | some b => some ((b.extract 0 8) ++ (b.extract 17 25) ++ (b.extract 34 42))

/-- Unpack a 24-byte `LE64(c0) || LE64(c1) || LE64(c2)` element (each limb `< 2^64`)
    into packed-17B integer without canonicality check (`fn72` `PK24_TO_17`). -/
def m2Pk24To17 (bs : ByteArray) : Int :=
  let c0 := decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00])
  let c1 := decodeScriptNum (bs.extract 8 16 ++ ByteArray.mk #[0x00])
  let c2 := decodeScriptNum (bs.extract 16 24 ++ ByteArray.mk #[0x00])
  m2Pack17_3 c0 c1 c2

/-! ## Section 2: Checked Zero-Pad Targets (0 B Malleability across Inputs 2..10) -/

/-- Exact `n`-byte all-zero byte array produced by `0 n OP_NUM2BIN`. -/
def m2ZeroPad (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

private theorem list_replicate_append_singleton (k : Nat) (x : UInt8) :
    List.replicate k x ++ [x] = List.replicate (k + 1) x := by
  induction k with
  | zero => rfl
  | succ m ih => simp [List.replicate, ih]

theorem padScriptNum_zero_eq_zeroPad (n : Nat) :
    padScriptNum (encodeScriptNum 0) n = some (m2ZeroPad n) := by
  unfold padScriptNum padScriptNumBytes encodeScriptNum m2ZeroPad
  cases n with
  | zero => rfl
  | succ k =>
    change Option.map (fun l => ByteArray.mk l.toArray)
      (some ([] ++ List.replicate k (0 : UInt8) ++ [0x00])) =
      some (ByteArray.mk (Array.replicate (k + 1) 0))
    simp only [Option.map_some, List.nil_append, list_replicate_append_singleton]
    rfl

/-- Exact checked zero-pad size (`60 B`) enforced by `fn127` (`ROLE_CODE_AIR`, Input 2). -/
def m2AirPadLen : Nat := 60

/-- Exact checked zero-pad size (`1,750 B`) enforced by `fn128` (`ROLE_GKR0`, Input 3). -/
def m2GkrPadLen : Nat := 1750

/-- Exact checked zero-pad target for `ROLE_T0` (`fn129`, Inputs 4, 5, 6):
    `5408 B` (`0x1520`) for Inputs 4 & 5, `4864 B` (`0x1300`) for Input 6. -/
def m2T0PadTarget (idx : Nat) : Nat :=
  if idx == 6 then 4864 else 5408

/-- Exact checked zero-pad target for `ROLE_T1` (`fn130`, Inputs 7, 8):
    `5408 B` (`0x1520`) for Input 7, `4864 B` (`0x1300`) for Input 8. -/
def m2T1PadTarget (idx : Nat) : Nat :=
  if idx == 8 then 4864 else 5408

/-- Exact checked zero-pad target (`4,288 B` = `0x10c0`) for `ROLE_T2` (`fn131`, Inputs 9, 10). -/
def m2T2PadTarget : Nat := 4288

/-! ## Section 3: `ROLE_HEAD` (`fn125`) BCH-2026 Transaction Output Introspection Spec -/

/-- Exact byte serialization of a single transaction output `out` inside `fn125` (`ROLE_HEAD`):
    `pad(value, 8) || pad(|tokCat|, 1) || tokCat || pad(|tokCom|, 2) || tokCom
     || pad(tokAmt, 8) || pad(|lockingBytecode|, 4) || lockingBytecode`. -/
def m2CtxOutputSer (out : TxOutput) : Option ByteArray := do
  let v ← padScriptNum (encodeScriptNum out.valueSatoshis) 8
  let tc := encodeTokenCategory out.token
  let tcLen ← padScriptNum (encodeScriptNum (Int.ofNat tc.size)) 1
  let cm := encodeTokenCommitment out.token
  let cmLen ← padScriptNum (encodeScriptNum (Int.ofNat cm.size)) 2
  let amt ← padScriptNum (encodeScriptNum (decodeScriptNum (encodeTokenAmount out.token))) 8
  let bc := out.lockingBytecode
  let bcLen ← padScriptNum (encodeScriptNum (Int.ofNat bc.size)) 4
  pure ((((v ++ (tcLen ++ tc)) ++ (cmLen ++ cm)) ++ amt) ++ (bcLen ++ bc))

/-- Exact recursive accumulator over outputs `i .. tx.outputs.size - 1` inside `fn125`'s
    output-introspection `OP_BEGIN ... OP_UNTIL` loop. -/
def m2CtxOutputsAcc (tx : Tx) (acc : ByteArray) : Nat → Nat → Option ByteArray
  | _, 0 => some acc
  | i, n + 1 => do
    let out ← tx.outputs[i]?
    let s ← m2CtxOutputSer out
    m2CtxOutputsAcc tx (acc ++ s) (i + 1) n

/-- Full SHA-256 transaction-outputs digest computed by `fn125` (`ROLE_HEAD`):
    `SHA256(pad(OUTCNT, 4) || ser(out_0) || ... || ser(out_{OUTCNT-1}))`. -/
def m2CtxHashOutputs (tx : Tx) : Option ByteArray := do
  let hdr ← padScriptNum (encodeScriptNum (Int.ofNat tx.outputs.size)) 4
  let body ← m2CtxOutputsAcc tx hdr 0 tx.outputs.size
  pure (Sha256.sha256 body)

/-! ## Section 4: Compositional Verified Execution Combinators -/

/-- Verified straight-line handler for `oracleExtend` / `FnSpec`. -/
def m2ExecSl (ora : M2CalleeOracle) (ops : Array Opcode) :
    Tx → Nat → List ByteArray → List ByteArray → Option (List ByteArray × List ByteArray × Nat) :=
  fun tx idx stk alt => slRun ora tx idx ops.toList stk alt

/-- Verified full control-flow handler for `oracleExtend` / `FnSpec`. -/
def m2ExecCF (ora : M2CalleeOracle) (ops : Array Opcode) (fuel : Nat) :
    Tx → Nat → List ByteArray → List ByteArray → Option (List ByteArray × List ByteArray × Nat) :=
  fun tx idx stk alt => m2Exec ora ops tx idx fuel 0 stk alt []

/-- Lift `slRun_full_sound` directly to `FnSpec`. -/
theorem m2FnSpec_of_sl {ora : M2CalleeOracle} {ops : Array Opcode}
    (hora : ∀ fn cfg, HasWhirM2Blake3Table fn → OkCfg cfg → OracleSound fn cfg ora) :
    FnSpec ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
      m2ExecSl ora ops tx idx sin alt = some (sout, altOut, cost)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hfn, hrun⟩
  rw [hfn]
  exact slRun_full_sound hcfg (hora fn cfg htbl hcfg) hact hrun

/-- Lift `m2Exec_sound` directly to `FnSpec` (quantified over arbitrary `fuel : Nat`). -/
theorem m2FnSpec_of_cf {ora : Nat → M2CalleeOracle} {ops : Array Opcode}
    (hora : ∀ fuel fn cfg, HasWhirM2Blake3Table fn → OkCfg cfg → OracleSound fn cfg (ora fuel)) :
    FnSpec ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
      ∃ fuel, m2ExecCF (ora fuel) ops fuel tx idx sin alt = some (sout, altOut, cost)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hfn, fuel, hrun⟩
  rw [hfn]
  exact m2Exec_sound hcfg (hora fuel fn cfg htbl hcfg) hrun cs ctrl hact

/-- Register a straight-line function `targetId` into an `OracleSound` tower in 1 line. -/
theorem oracleSound_extend_sl {fn : List (ByteArray × ByteArray)} {cfg : VmConfig}
    {ora subOra : M2CalleeOracle} (hcfg : OkCfg cfg)
    (hora : OracleSound fn cfg ora) (hsub : OracleSound fn cfg subOra)
    {targetId body : ByteArray} {bodyOps : Array Opcode}
    (hlk : fnLookup fn targetId = some body)
    (hdec : decodeBytecode body = some bodyOps) :
    OracleSound fn cfg (oracleExtend ora targetId (m2ExecSl subOra bodyOps)) := by
  exact oracleSound_extend hora hlk hdec (fun tx idx stk alt stk' alt' cost h cs ctrl hact =>
    slRun_full_sound hcfg hsub hact h)

/-- Register a control-flow function `targetId` into an `OracleSound` tower in 1 line. -/
theorem oracleSound_extend_cf {fn : List (ByteArray × ByteArray)} {cfg : VmConfig}
    {ora subOra : M2CalleeOracle} (hcfg : OkCfg cfg)
    (hora : OracleSound fn cfg ora) (hsub : OracleSound fn cfg subOra)
    {targetId body : ByteArray} {bodyOps : Array Opcode} (fuel : Nat)
    (hlk : fnLookup fn targetId = some body)
    (hdec : decodeBytecode body = some bodyOps) :
    OracleSound fn cfg (oracleExtend ora targetId (m2ExecCF subOra bodyOps fuel)) := by
  exact oracleSound_extend hora hlk hdec (fun tx idx stk alt stk' alt' cost h cs ctrl hact =>
    m2Exec_sound hcfg hsub h cs ctrl hact)

end CashVM.WhirM2Blake3Spec
