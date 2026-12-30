/-
  Plonky3D28CertRoleHead.lean
  ===========================
  100% pure-kernel Hoare certification of the FINAL function (`102 / 102`):
    - `fn[1]` (`id=0x03e8 = 1000`, Input 0 `ROLE_HEAD`, 1,040 B, 562 ops, 12 loops, 0 ifs)

  Certifies:
    1. Input-stack arity (`DEPTH = 1`) & HEAD blob length (`9,803 B`) + `fn[31]` flat field split.
    2. Full CashVM transaction-output serialization loop (`OP_TXOUTPUTCOUNT`, `OP_OUTPUTVALUE`,
       `OP_OUTPUTTOKENCATEGORY`, `OP_OUTPUTTOKENCOMMITMENT`, `OP_OUTPUTTOKENAMOUNT`, `OP_OUTPUTBYTECODE`)
       and SHA-256 -> 4×7B zero-padded binding against `f6`.
    3. Complete Fiat-Shamir transcript (`fn[42]`), characteristic polynomials (`fn[5]`) of `zeta` and `g * zeta`,
       94-block EF3 DEEP evaluation accumulation (`f2`), and byte-exact reconstruction of the 291-byte
       public-summary field `f4` (`17×3B` queries + `30×8B` Fp values).
    4. Vanishing/Lagrange basis computation, non-zero checks `zeta^1024 ≠ ±1`, 2×51 u64 witness unpacks (`fn[84]`),
       and all 5 concrete AIR constraint DAG chunks (`fn[88]`).
    5. Cross-input handoff reading Input 1 `ROLE_CODE`'s 24-byte `aux` result (`1 OP_INPUTBYTECODE`),
       8-chunk quotient polynomial recomposition (`fn[17]` + `fn[6]`), and the final Plonky3 STARK AIR identity:
         `aux * alpha^29 + air1 == (inv8 * qacc) * (zeta^1024 - 1) * (zeta - 1) * (zeta - g^{-1})`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

import CashVM.Plonky3D28CertDagEval
import CashVM.Plonky3D28CertRoleQuery

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Local Helpers, Introspection Wrappers & Constants -/

private theorem p3_fn1_lt (ip : Nat) (h : ip < 562) : ip < p3FnOps_1.size := by
  rw [p3FnOps_1_size]; exact h

private theorem p3rh_get_eq {ops : Array Opcode} {i j : Nat} (heq : i = j)
    (hi : i < ops.size) (hj : j < ops.size) (op : Opcode) (h : ops[j]'hj = op) : ops[i]'hi = op := by
  subst heq; exact h

private theorem p3rh_fits_nat (n : Nat) (h : n < 256 ^ 16) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 16 (by decide) h

private theorem p3rh_fits_fp {x : Int} (hx : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt hx.1 (Int.lt_trans hx.2 (by unfold P pGoldilocks; decide : P < (256 ^ 8 : Int))) (by decide)

private theorem p3rh_not_succ_toBool (n : Nat) :
    toBool (encodeScriptNum (if (Int.ofNat (n + 1) == 0) = true then 1 else 0)) = false := by
  have h : (Int.ofNat (n + 1) == 0) = false := beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [h]; exact toBool_zero_false

private theorem p3rh_sub_nat {a b : Nat} (h : b ≤ a) :
    (Int.ofNat a - Int.ofNat b : Int) = Int.ofNat (a - b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3rh_add_nat (a b : Nat) :
    (Int.ofNat a + Int.ofNat b : Int) = Int.ofNat (a + b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3rh_rem_app (l1 l2 : List ByteArray) (k : Nat) (x : ByteArray) (l2' : List ByteArray)
    (h : removeAt k l2 = some (x, l2')) : removeAt (l1.length + k) (l1 ++ l2) = some (x, l1 ++ l2') := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simp only [List.length_cons, List.cons_append, Nat.succ_add, removeAt, ih]

private theorem p3rh_get_app_right (l1 l2 : List ByteArray) (k : Nat) (v : ByteArray)
    (h : l2[k]? = some v) : (l1 ++ l2)[l1.length + k]? = some v := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simpa [Nat.succ_add] using ih

private theorem rt_txOutputCount {ops : Array Opcode} {ip cs idx : Nat}
    {s alt : List ByteArray} {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {cfg : VmConfig} {n : Nat} {sEnd : VmState}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opTxOutputCount)
    (hrest : RunsTo n
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tx.outputs.size) :: s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd) :
    RunsTo (1 + n)
      { ops := ops, ip := ip, codeSep := cs, stack := s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd :=
  runsTo_trans (step1_txOutputCount _ rfl hact hip hop) hrest

private theorem rt_outputValue {ops : Array Opcode} {ip cs idx k : Nat} {out : TxOutput}
    {r alt : List ByteArray} {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {cfg : VmConfig} {n : Nat} {sEnd : VmState}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOutputValue)
    (hk : FitsNum (Int.ofNat k)) (hout : tx.outputs[k]? = some out)
    (hrest : RunsTo n
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum out.valueSatoshis :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd) :
    RunsTo (1 + n)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd :=
  runsTo_trans (step1_outputValue _ k out r rfl hcfg hact hip hop hk rfl hout) hrest

private theorem rt_outputTokenCategory {ops : Array Opcode} {ip cs idx k : Nat} {out : TxOutput}
    {r alt : List ByteArray} {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {cfg : VmConfig} {n : Nat} {sEnd : VmState}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOutputTokenCategory)
    (hk : FitsNum (Int.ofNat k)) (hout : tx.outputs[k]? = some out)
    (hrest : RunsTo n
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeTokenCategory out.token :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd) :
    RunsTo (1 + n)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd :=
  runsTo_trans (step1_outputTokenCategory _ k out r rfl hcfg hact hip hop hk rfl hout) hrest

private theorem rt_outputTokenCommitment {ops : Array Opcode} {ip cs idx k : Nat} {out : TxOutput}
    {r alt : List ByteArray} {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {cfg : VmConfig} {n : Nat} {sEnd : VmState}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOutputTokenCommitment)
    (hk : FitsNum (Int.ofNat k)) (hout : tx.outputs[k]? = some out)
    (hsz : (encodeTokenCommitment out.token).data.size ≤ 10000)
    (hrest : RunsTo n
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeTokenCommitment out.token :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd) :
    RunsTo (1 + n)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd :=
  runsTo_trans (step1_outputTokenCommitment _ k out r rfl hcfg hact hip hop hk rfl hout hsz) hrest

private theorem rt_outputTokenAmount {ops : Array Opcode} {ip cs idx k : Nat} {out : TxOutput}
    {r alt : List ByteArray} {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {cfg : VmConfig} {n : Nat} {sEnd : VmState}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOutputTokenAmount)
    (hk : FitsNum (Int.ofNat k)) (hout : tx.outputs[k]? = some out)
    (hrest : RunsTo n
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeTokenAmount out.token :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd) :
    RunsTo (1 + n)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd :=
  runsTo_trans (step1_outputTokenAmount _ k out r rfl hcfg hact hip hop hk rfl hout) hrest

private theorem rt_outputBytecode {ops : Array Opcode} {ip cs idx k : Nat} {out : TxOutput}
    {r alt : List ByteArray} {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {cfg : VmConfig} {n : Nat} {sEnd : VmState}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOutputBytecode)
    (hk : FitsNum (Int.ofNat k)) (hout : tx.outputs[k]? = some out)
    (hsz : out.lockingBytecode.data.size ≤ 10000)
    (hrest : RunsTo n
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := out.lockingBytecode :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd) :
    RunsTo (1 + n)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } sEnd :=
  runsTo_trans (step1_outputBytecode _ k out r rfl hcfg hact hip hop hk rfl hout hsz) hrest

private theorem p3rh_pad_some {bs : ByteArray} {len : Nat}
    (h : (padScriptNum bs len).isSome = true) :
    padScriptNum bs len = some (match padScriptNum bs len with | some b => b | none => ByteArray.empty) := by
  cases hp : padScriptNum bs len with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some b => rfl

private theorem p3rh_splitSign_len (l : List UInt8) : (splitSign l).2.length = l.length := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b' :: rest => simp only [splitSign, List.length_cons]; rw [p3rh_splitSign_len (b' :: rest)]; simp only [List.length_cons]

private theorem p3rh_pad_size {bs out : ByteArray} {len : Nat}
    (h : padScriptNum bs len = some out) : out.size = len := by
  unfold padScriptNum padScriptNumBytes at h
  by_cases hgt : bs.data.toList.length > len
  · simp only [hgt, ↓reduceIte] at h; cases h
  · by_cases heq : bs.data.toList.length == len
    · simp only [hgt, ↓reduceIte, heq, Option.map_some, Option.some.injEq] at h
      subst h
      have hEqN : bs.data.toList.length = len := eq_of_beq heq
      simp only [ByteArray.size, List.size_toArray]; exact hEqN
    · simp only [hgt, ↓reduceIte, heq, Bool.false_eq_true, Option.map_some, Option.some.injEq] at h
      subst h
      have hne : bs.data.toList.length ≠ len := by intro hc; exact heq (beq_iff_eq.mpr hc)
      have hmag := p3rh_splitSign_len bs.data.toList
      simp only [ByteArray.size, List.size_toArray, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega

private theorem p3rh_pad_nat_u32 (n : Nat) (h : n < 256 ^ 3) :
    (padScriptNum (encodeScriptNum (Int.ofNat n)) 4).isSome = true := by
  have hlen : (encodeScriptNum (Int.ofNat n)).data.toList.length ≤ 4 := by
    have hnat : (encodeNatLE n).length ≤ 3 := encodeNatLE_length_le 3 n h
    change (encodeScriptNumBytes (Int.ofNat n)).length ≤ 4
    cases n with
    | zero => simp [encodeScriptNumBytes]
    | succ m =>
      unfold encodeScriptNumBytes; dsimp only
      have ha := attachSign_length_le false (encodeNatLE (m + 1)); omega
  unfold padScriptNum padScriptNumBytes
  have hng : ¬ ((encodeScriptNum (Int.ofNat n)).data.toList.length > 4) := by omega
  simp only [hng, ↓reduceIte]; split <;> rfl

private theorem p3rh_pad_u24 (n : Nat) (h : n < 8388608) :
    (padScriptNum (encodeScriptNum (Int.ofNat n)) 3).isSome = true := by
  have hlen : (encodeScriptNum (Int.ofNat n)).data.toList.length ≤ 3 := by
    by_cases hsmall : n < 65536
    · have hnat : (encodeNatLE n).length ≤ 2 := encodeNatLE_length_le 2 n (by omega)
      change (encodeScriptNumBytes (Int.ofNat n)).length ≤ 3
      cases n with
      | zero => simp [encodeScriptNumBytes]
      | succ m =>
        unfold encodeScriptNumBytes; dsimp only
        have ha := attachSign_length_le false (encodeNatLE (m + 1)); omega
    · have hn0 : n ≠ 0 := by omega
      have hq1 : n / 256 ≠ 0 := by omega
      have hq2 : n / 256 / 256 ≠ 0 := by omega
      have hq3 : n / 256 / 256 / 256 = 0 := by omega
      have henc : encodeNatLE n = [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256), UInt8.ofNat ((n / 256 / 256) % 256)] := by
        conv => lhs; unfold encodeNatLE; simp [hn0]
        conv => lhs; arg 2; unfold encodeNatLE; simp [hq1]
        conv => lhs; arg 2; arg 2; unfold encodeNatLE; simp [hq2]
        conv => lhs; arg 2; arg 2; arg 2; unfold encodeNatLE; simp [hq3]
      have htop : (n / 256 / 256) % 256 < 128 := by omega
      have hnotge : ¬ (128 ≤ (n / 256 / 256) % 256) := by omega
      have h128 : ∀ m : Nat, m < 128 → (UInt8.ofNat m &&& (0x80 : UInt8)) = 0 := by decide
      have hbit : (UInt8.ofNat ((n / 256 / 256) % 256) &&& (0x80 : UInt8)) = 0 := h128 _ htop
      change (encodeScriptNumBytes (Int.ofNat n)).length ≤ 3
      cases hcases : n with
      | zero => omega
      | succ m =>
        unfold encodeScriptNumBytes; dsimp only
        rw [← hcases, henc]
        simp [attachSign, hbit, hnotge]
  unfold padScriptNum padScriptNumBytes
  have hng : ¬ ((encodeScriptNum (Int.ofNat n)).data.toList.length > 3) := by omega
  simp only [hng, ↓reduceIte]; split <;> rfl

private theorem p3rh_pad_fp9 {x : Int} (hx : FpCanon x) :
    (padScriptNum (encodeScriptNum x) 9).isSome = true := by
  have hlen : (encodeScriptNum x).data.toList.length ≤ 9 := by
    have hx1 := hx.1; have hx2 := hx.2; unfold P pGoldilocks at hx2
    change (encodeScriptNumBytes x).length ≤ 9
    cases h : x with
    | ofNat m =>
      cases m with
      | zero => simp [encodeScriptNumBytes]
      | succ k =>
        unfold encodeScriptNumBytes; dsimp only
        rw [h] at hx2; simp only [Int.ofNat_eq_natCast] at hx2
        have hnat : (encodeNatLE (k + 1)).length ≤ 8 := encodeNatLE_length_le 8 (k + 1) (by omega)
        have ha := attachSign_length_le false (encodeNatLE (k + 1)); omega
    | negSucc k => omega
  unfold padScriptNum padScriptNumBytes
  have hng : ¬ ((encodeScriptNum x).data.toList.length > 9) := by omega
  simp only [hng, ↓reduceIte]; split <;> rfl

private theorem p3rh_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ba_ext
  rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.take_left]

private theorem p3rh_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext
  rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.drop_left]
  apply List.take_of_length_le
  change b.data.size ≤ (a ++ b).data.size - a.data.size
  rw [ba_data_append, Array.size_append]; omega

private theorem p3rh_unpack_step (bs : ByteArray) (n : Nat) (r : List ByteArray) :
    p3UnpackU64Push bs (n + 1) r =
      p3UnpackU64Push (bs.extract 8 bs.size) n (encodeScriptNum (decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0])) :: r) := rfl

private theorem p3rh_unpack_zero (bs : ByteArray) (r : List ByteArray) :
    p3UnpackU64Push bs 0 r = r := rfl

private theorem p3rh_trUnpack_step (bs : ByteArray) (n : Nat) (r : List ByteArray) :
    p3TrUnpackU64Push bs (n + 1) r =
      p3TrUnpackU64Push (bs.extract 8 bs.size) n (encodeScriptNum (Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)) :: r) := rfl

private theorem p3rh_trUnpack_zero (bs : ByteArray) (r : List ByteArray) :
    p3TrUnpackU64Push bs 0 r = r := rfl

private theorem p3rh_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

/-! ## ScriptNum & Hardcoded Field Constants in `fn[1]` -/

private theorem p3rh_enc_1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
  encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_2 : encodeScriptNum (Int.ofNat 2) = p3FnId_88 :=
  encodeScriptNum_of_pos_bytes 2 [2] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
  encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_4 : encodeScriptNum (Int.ofNat 4) = p3FnId_97 :=
  encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_5 : encodeScriptNum (Int.ofNat 5) = p3FnId_100 :=
  encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_9 : encodeScriptNum (Int.ofNat 9) = p3FnId_101 :=
  encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_10 : encodeScriptNum (Int.ofNat 10) = p3FnId_96 :=
  encodeScriptNum_of_pos_bytes 10 [10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_11 : encodeScriptNum (Int.ofNat 11) = p3FnId_69 :=
  encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_16 : encodeScriptNum (Int.ofNat 16) = p3FnId_21 :=
  encodeScriptNum_of_pos_bytes 16 [16] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rh_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_21 : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_23 : ByteArray.mk #[0x17] = encodeScriptNum (Int.ofNat 23) :=
  (encodeScriptNum_of_pos_bytes 23 [0x17] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_25 : ByteArray.mk #[0x19] = encodeScriptNum (Int.ofNat 25) :=
  (encodeScriptNum_of_pos_bytes 25 [0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_26 : ByteArray.mk #[0x1a] = encodeScriptNum (Int.ofNat 26) :=
  (encodeScriptNum_of_pos_bytes 26 [0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_28 : ByteArray.mk #[0x1c] = encodeScriptNum (Int.ofNat 28) :=
  (encodeScriptNum_of_pos_bytes 28 [0x1c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_30 : ByteArray.mk #[0x1e] = encodeScriptNum (Int.ofNat 30) :=
  (encodeScriptNum_of_pos_bytes 30 [0x1e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_34 : ByteArray.mk #[0x22] = encodeScriptNum (Int.ofNat 34) :=
  (encodeScriptNum_of_pos_bytes 34 [0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_35 : ByteArray.mk #[0x23] = encodeScriptNum (Int.ofNat 35) :=
  (encodeScriptNum_of_pos_bytes 35 [0x23] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_50 : ByteArray.mk #[0x32] = encodeScriptNum (Int.ofNat 50) :=
  (encodeScriptNum_of_pos_bytes 50 [0x32] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_79 : ByteArray.mk #[0x4f] = encodeScriptNum (Int.ofNat 79) :=
  (encodeScriptNum_of_pos_bytes 79 [0x4f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_111 : ByteArray.mk #[0x6f] = encodeScriptNum (Int.ofNat 111) :=
  (encodeScriptNum_of_pos_bytes 111 [0x6f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_624 : ByteArray.mk #[0x70, 0x02] = encodeScriptNum (Int.ofNat 624) :=
  (encodeScriptNum_of_pos_bytes 624 [0x70, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_1080 : ByteArray.mk #[0x38, 0x04] = encodeScriptNum (Int.ofNat 1080) :=
  (encodeScriptNum_of_pos_bytes 1080 [0x38, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_1104 : ByteArray.mk #[0x50, 0x04] = encodeScriptNum (Int.ofNat 1104) :=
  (encodeScriptNum_of_pos_bytes 1104 [0x50, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_9803 : ByteArray.mk #[0x4b, 0x26] = encodeScriptNum (Int.ofNat 9803) :=
  (encodeScriptNum_of_pos_bytes 9803 [0x4b, 0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

def p3Fn1ShiftG : Int := 11353340290879379826
def p3Fn1ScaleInv : Int := 70368744161280
def p3Fn1G0 : Int := 18313969216480739777
def p3Fn1G0Q : Int := 14267896205310969465
def p3Fn1Inv8 : Int := 2305843008676823040

private theorem p3rh_enc_P : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes 18446744069414584321 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_shiftG : ByteArray.mk #[0x72, 0xd9, 0xfe, 0x8b, 0xd7, 0x2a, 0x8f, 0x9d, 0x00] = encodeScriptNum p3Fn1ShiftG :=
  (encodeScriptNum_of_pos_bytes 11353340290879379826 [0x72, 0xd9, 0xfe, 0x8b, 0xd7, 0x2a, 0x8f, 0x9d] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_scaleInv : ByteArray.mk #[0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f] = encodeScriptNum p3Fn1ScaleInv :=
  (encodeScriptNum_of_pos_bytes 70368744161280 [0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_g0 : ByteArray.mk #[0xc1, 0x01, 0xc6, 0x87, 0xf8, 0x49, 0x28, 0xfe, 0x00] = encodeScriptNum p3Fn1G0 :=
  (encodeScriptNum_of_pos_bytes 18313969216480739777 [0xc1, 0x01, 0xc6, 0x87, 0xf8, 0x49, 0x28, 0xfe] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_g0q : ByteArray.mk #[0x79, 0x46, 0xb4, 0x11, 0x01, 0xc0, 0x01, 0xc6, 0x00] = encodeScriptNum p3Fn1G0Q :=
  (encodeScriptNum_of_pos_bytes 14267896205310969465 [0x79, 0x46, 0xb4, 0x11, 0x01, 0xc0, 0x01, 0xc6] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rh_enc_inv8 : ByteArray.mk #[0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x1f] = encodeScriptNum p3Fn1Inv8 :=
  (encodeScriptNum_of_pos_bytes 2305843008676823040 [0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3rh_consts_canon :
    FpCanon p3Fn1ShiftG ∧ FpCanon p3Fn1ScaleInv ∧ FpCanon p3Fn1G0 ∧
    FpCanon p3Fn1G0Q ∧ FpCanon p3Fn1Inv8 ∧ FpCanon p3Inv32 := by
  refine ⟨⟨by decide, by unfold P pGoldilocks p3Fn1ShiftG; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn1ScaleInv; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn1G0; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn1G0Q; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn1Inv8; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Inv32; decide⟩⟩

/-! ## Pure Mathematical Specifications for `fn[1]` (`ROLE_HEAD`) -/

/-- Exact 4×7B zero-padded SHA-256 digest of serialized transaction outputs (`ip=62..89`). -/
def p3Fn1HashOutputs (outs : Array TxOutput) : ByteArray :=
  let dig := Sha256.sha256 (serializeOutputsVm outs)
  let r0 := dig.extract 7 dig.size
  let r1 := r0.extract 7 r0.size
  let r2 := r1.extract 7 r1.size
  (dig.extract 0 7 ++ zeroByte) ++
    ((r0.extract 0 7 ++ zeroByte) ++
      ((r1.extract 0 7 ++ zeroByte) ++
        (r2.extract 0 7 ++ zeroByte)))

/-- `n` squeezed query integers (each `< 8388608 = 2^23`) matching `p3SqueezeQueries`. -/
def p3Fn1QueryInts : Nat → ByteArray → ByteArray → List Int → List Int
  | 0, _, _, acc => acc
  | k + 1, dig, buf, acc =>
    let res := p3FsWord dig buf
    p3Fn1QueryInts k res.1 res.2.1 ((res.2.2 % 8388608) :: acc)

private theorem p3rh_fsWord_nonneg (dig buf : ByteArray) : 0 ≤ (p3FsWord dig buf).2.2 := by
  unfold p3FsWord
  split <;> dsimp only <;> unfold p3WordBE <;> exact Int.natCast_nonneg _

private theorem p3Fn1QueryInts_eq (n : Nat) (dig buf : ByteArray) (accI : List Int) (base : List ByteArray) :
    (p3SqueezeQueries n dig buf (accI.map encodeScriptNum ++ base)).2.2 =
      (p3Fn1QueryInts n dig buf accI).map encodeScriptNum ++ base := by
  induction n generalizing dig buf accI with
  | zero => rfl
  | succ k ih =>
    unfold p3SqueezeQueries p3Fn1QueryInts
    exact ih _ _ (((p3FsWord dig buf).2.2 % 8388608) :: accI)

private theorem p3Fn1QueryInts_props (n : Nat) (dig buf : ByteArray) (accI : List Int)
    (hacc : ∀ q ∈ accI, 0 ≤ q ∧ q < 8388608) :
    (p3Fn1QueryInts n dig buf accI).length = n + accI.length ∧
    ∀ q ∈ p3Fn1QueryInts n dig buf accI, 0 ≤ q ∧ q < 8388608 := by
  induction n generalizing dig buf accI with
  | zero => exact ⟨by dsimp only [p3Fn1QueryInts]; omega, hacc⟩
  | succ k ih =>
    have hnn := p3rh_fsWord_nonneg dig buf
    have hq0 : 0 ≤ (p3FsWord dig buf).2.2 % 8388608 := Int.emod_nonneg _ (by decide)
    have hq1 : (p3FsWord dig buf).2.2 % 8388608 < 8388608 := Int.emod_lt_of_pos _ (by decide)
    have hnext : ∀ q ∈ (((p3FsWord dig buf).2.2 % 8388608) :: accI), 0 ≤ q ∧ q < 8388608 := by
      intro q hq; cases hq with
      | head => exact ⟨hq0, hq1⟩
      | tail _ h => exact hacc q h
    have r := ih (p3FsWord dig buf).1 (p3FsWord dig buf).2.1 (((p3FsWord dig buf).2.2 % 8388608) :: accI) hnext
    exact ⟨by dsimp only [p3Fn1QueryInts]; rw [r.1]; simp only [List.length_cons]; omega, r.2⟩

/-- `n`-step EF3 evaluation accumulation over `f2` (`loop2`, `loop3`, `loop4`):
    returns `(remBuf, m', acc')`. -/
def p3Fn1AccumEF3 : Nat → ByteArray → P3EF3 → P3EF3 → P3EF3 → ByteArray × P3EF3 × P3EF3
  | 0, bs, _, m, acc => (bs, m, acc)
  | k + 1, bs, p, m, acc =>
    let prod := P3EF3.mul m (p3UnpackEF3At0 bs)
    p3Fn1AccumEF3 k (bs.extract 24 bs.size) p (P3EF3.mul m p)
      ⟨acc.c0 + prod.c0, acc.c1 + prod.c1, acc.c2 + prod.c2⟩

/-- All `n` consecutive 24-byte EF3 blocks in `bs` are canonical (`< P`). -/
def p3Fn1BlocksCanon : Nat → ByteArray → Prop
  | 0, _ => True
  | k + 1, bs => (p3UnpackEF3At0 bs).canonical ∧ p3Fn1BlocksCanon k (bs.extract 24 bs.size)

private theorem p3Fn1AccumEF3_props (n : Nat) (bs : ByteArray) (p m acc : P3EF3) (bound : Nat)
    (hacc : 0 ≤ acc.c0 ∧ acc.c0 ≤ bound * P ∧ 0 ≤ acc.c1 ∧ acc.c1 ≤ bound * P ∧ 0 ≤ acc.c2 ∧ acc.c2 ≤ bound * P)
    (hm : m.canonical) :
    let res := p3Fn1AccumEF3 n bs p m acc
    res.2.1.canonical ∧
    0 ≤ res.2.2.c0 ∧ res.2.2.c0 ≤ (bound + n) * P ∧
    0 ≤ res.2.2.c1 ∧ res.2.2.c1 ≤ (bound + n) * P ∧
    0 ≤ res.2.2.c2 ∧ res.2.2.c2 ≤ (bound + n) * P := by
  induction n generalizing bs m acc bound with
  | zero =>
    dsimp only [p3Fn1AccumEF3]
    have h0 : ((bound : Int) + ((0 : Nat) : Int)) = (bound : Int) := by omega
    rw [h0]; exact ⟨hm, hacc⟩
  | succ k ih =>
    dsimp only [p3Fn1AccumEF3]
    have hp := p3ef3_mul_canon m (p3UnpackEF3At0 bs)
    have hnext :
        0 ≤ acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ∧
        acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ∧
        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ∧
        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ≤ ↑(bound + 1) * P := by
      have h1 : (↑(bound + 1) : Int) * P = (↑bound : Int) * P + P := by
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]
      rw [h1]
      have h00 := hp.1.1; have h01 := hp.1.2
      have h10 := hp.2.1.1; have h11 := hp.2.1.2
      have h20 := hp.2.2.1; have h21 := hp.2.2.2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have r := ih (bs.extract 24 bs.size) (P3EF3.mul m p)
      ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
       acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
       acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ (bound + 1) hnext (p3ef3_mul_canon m p)
    have hEqC : (↑(bound + 1) + ↑k : Int) = (↑bound + ↑(k + 1) : Int) := by
      simp only [Int.natCast_add, Int.natCast_one]; omega
    rw [hEqC] at r
    exact r

private theorem p3rh_fits_mulP {x : Int} {k : Nat} (hk : k ≤ 100) (h0 : 0 ≤ x) (h1 : x ≤ k * P) :
    FitsNum x := by
  have hP : P < (256 ^ 8 : Int) := by unfold P pGoldilocks; decide
  have hkP : Int.ofNat k * P < (256 ^ 10 : Int) := by
    have h100 : (100 : Int) * P < 256 ^ 10 := by unfold P pGoldilocks; decide
    have hP0 : (0 : Int) ≤ P := by unfold P pGoldilocks; decide
    have hkLe : Int.ofNat k ≤ 100 := by simp only [Int.ofNat_eq_natCast]; omega
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right hkLe hP0) h100
  exact fitsNum_of_nonneg_lt h0 (Int.lt_of_le_of_lt h1 hkP) (by decide)

/-- Pack `qs` (rolled deepest-first) as 3-byte LE integers (`loop5`, `ip=173..187`). -/
def p3Fn1PackQ : List Int → ByteArray → ByteArray
  | [], buf => buf
  | q :: qs, buf => p3Fn1PackQ qs (buf ++ uLeBytes q 3)

/-- Pack `xs` (rolled deepest-first) as 8-byte LE `x % P` values (`loop6`, `ip=190..208`). -/
def p3Fn1PackFp : List Int → ByteArray → ByteArray
  | [], buf => buf
  | x :: xs, buf => p3Fn1PackFp xs (buf ++ (uLeBytes (x % P) 9).extract 0 8)

/-- 5-step vanishing product `loop7` (`ip=323..328`, `fn[28]`): returns `(m', c')`. -/
def p3Fn1Loop7 : Nat → P3EF3 → P3EF3 → P3EF3 × P3EF3
  | 0, m, c => (m, c)
  | k + 1, m, c => p3Fn1Loop7 k (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩) (P3EF3.sq c)

/-- 7-step quotient prefix-product `loop10` (`ip=417..422`, `fn[17]`): returns `(g', acc', altEF3s)`. -/
def p3Fn1Loop10 : Nat → P3EF3 → Int → P3EF3 → List P3EF3 → Int × P3EF3 × List P3EF3
  | 0, _, g, acc, ps => (g, acc, ps)
  | k + 1, z, g, acc, ps =>
    p3Fn1Loop10 k z (fpMul g p3Fn17Step) (P3EF3.mul acc (p3Fn17Factor z g)) (acc :: ps)

/-- 8-step quotient recomposition `loop11` (`ip=452..457`, `fn[6]`): returns `(remBuf, g', y', acc')`. -/
def p3Fn1Loop11 : List P3EF3 → ByteArray → Int → P3EF3 → P3EF3 → P3EF3 → ByteArray × Int × P3EF3 × P3EF3
  | [], bs, g, y, acc, _ => (bs, g, y, acc)
  | p :: ps, bs, g, y, acc, z =>
    let v := p3Fn6EvalTriple (bs.extract 0 72)
    let acc' := P3EF3.add acc (P3EF3.mul (P3EF3.mul y p) v)
    let gz := P3EF3.scale z g
    let y' := P3EF3.mul y ⟨fpSub gz.c0 1, gz.c1, gz.c2⟩
    p3Fn1Loop11 ps (p3Fn6NextBuf bs) (fpMul g p3Fn6StepG) y' acc' z

private theorem p3Fn1Loop10_props (n : Nat) (z : P3EF3) (g : Int) (acc : P3EF3) (ps : List P3EF3)
    (hg : FpCanon g) (hacc : acc.canonical) (hps : ∀ p ∈ ps, p.canonical) :
    let res := p3Fn1Loop10 n z g acc ps
    FpCanon res.1 ∧ res.2.1.canonical ∧ res.2.2.length = n + ps.length ∧
    ∀ p ∈ res.2.2, p.canonical := by
  induction n generalizing g acc ps with
  | zero => exact ⟨hg, hacc, by dsimp only [p3Fn1Loop10]; omega, hps⟩
  | succ k ih =>
    have hg' : FpCanon (fpMul g p3Fn17Step) := by
      unfold fpMul; exact ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
    have hps' : ∀ p ∈ (acc :: ps), p.canonical := by
      intro p hp; cases hp with | head => exact hacc | tail _ h => exact hps p h
    have r := ih (fpMul g p3Fn17Step) (P3EF3.mul acc (p3Fn17Factor z g)) (acc :: ps) hg' (p3ef3_mul_canon _ _) hps'
    exact ⟨r.1, r.2.1, by dsimp only [p3Fn1Loop10]; rw [r.2.2.1]; simp only [List.length_cons]; omega, r.2.2.2⟩

private theorem p3Fn1Loop11_canon (ps : List P3EF3) (bs : ByteArray) (g : Int) (y acc z : P3EF3)
    (hy : y.canonical) (hacc : acc.canonical) :
    (p3Fn1Loop11 ps bs g y acc z).2.2.2.canonical := by
  induction ps generalizing bs g y acc with
  | nil => exact hacc
  | cons p ps' ih =>
    dsimp only [p3Fn1Loop11]
    have hacc' : (P3EF3.add acc (P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple (bs.extract 0 72)))).canonical := by
      unfold P3EF3.add
      exact ⟨⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
             ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
             ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩⟩
    exact ih _ _ _ _ (p3ef3_mul_canon _ _) hacc'

private theorem p3rh_ef3_scale_canon (a : P3EF3) (s : Int) : (P3EF3.scale a s).canonical := by
  unfold P3EF3.scale
  exact ⟨⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
         ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
         ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩⟩

private theorem p3rh_ef3_add_canon (a b : P3EF3) : (P3EF3.add a b).canonical := by
  unfold P3EF3.add
  exact ⟨⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
         ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
         ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩⟩

private theorem p3rh_ef3_pow2k_canon (a : P3EF3) (k : Nat) (ha : a.canonical) :
    (P3EF3.pow2k a k).canonical := by
  induction k generalizing a with
  | zero => exact ha
  | succ m ih => exact ih (P3EF3.sq a) (p3ef3_mul_canon a a)

private theorem p3rh_fpSub_canon (a b : Int) : FpCanon (fpSub a b) := by
  unfold fpSub
  exact ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3rh_scale_pre {a : P3EF3} {s : Int} (ha : a.canonical) (hs : FpCanon s) :
    FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧ FitsNum s ∧
    FitsNum (a.c0 * s) ∧ FitsNum (a.c1 * s) ∧ FitsNum (a.c2 * s) ∧
    0 ≤ a.c0 * s ∧ 0 ≤ a.c1 * s ∧ 0 ≤ a.c2 * s := by
  have hmul : ∀ {x y : Int}, FpCanon x → FpCanon y → FitsNum (x * y) ∧ 0 ≤ x * y := by
    intro x y hx hy
    have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
    have hnn := Int.mul_nonneg hx1 hy1
    have hlt : x * y < (256 ^ 16 : Int) := by
      have h1 : x * y ≤ P * P := Int.mul_le_mul (by omega) (by omega) hy1 (by unfold P pGoldilocks; decide)
      have h2 : P * P < (256 ^ 16 : Int) := by unfold P pGoldilocks; decide
      omega
    exact ⟨fitsNum_of_nonneg_lt hnn hlt (by decide), hnn⟩
  have h0 := hmul ha.1 hs; have h1 := hmul ha.2.1 hs; have h2 := hmul ha.2.2 hs
  exact ⟨p3rh_fits_fp ha.1, p3rh_fits_fp ha.2.1, p3rh_fits_fp ha.2.2, p3rh_fits_fp hs,
         h0.1, h1.1, h2.1, h0.2, h1.2, h2.2⟩

private theorem p3rh_add_pre {a b : P3EF3} (ha : a.canonical) (hb : b.canonical) :
    FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
    FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
    FitsNum (a.c0 + b.c0) ∧ FitsNum (a.c1 + b.c1) ∧ FitsNum (a.c2 + b.c2) ∧
    0 ≤ a.c0 + b.c0 ∧ 0 ≤ a.c1 + b.c1 ∧ 0 ≤ a.c2 + b.c2 := by
  have hadd : ∀ {x y : Int}, FpCanon x → FpCanon y → FitsNum (x + y) ∧ 0 ≤ x + y := by
    intro x y hx hy
    have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
    have h2P : 2 * P < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
    exact ⟨fitsNum_of_nonneg_lt (by omega) (by omega : x + y < (256 ^ 9 : Int)) (by decide), by omega⟩
  have h0 := hadd ha.1 hb.1; have h1 := hadd ha.2.1 hb.2.1; have h2 := hadd ha.2.2 hb.2.2
  exact ⟨p3rh_fits_fp ha.1, p3rh_fits_fp ha.2.1, p3rh_fits_fp ha.2.2,
         p3rh_fits_fp hb.1, p3rh_fits_fp hb.2.1, p3rh_fits_fp hb.2.2,
         h0.1, h1.1, h2.1, h0.2, h1.2, h2.2⟩

private theorem p3rh_charPoly_canon (a : P3EF3) (ha : a.canonical) :
    let cp := p3CharPoly a
    FpCanon cp.trace ∧ FpCanon cp.minorSum ∧ FpCanon cp.norm ∧
    FpCanon (fpSub a.c0 cp.trace) ∧ FpCanon a.c1 ∧ FpCanon a.c2 ∧ cp.adj.canonical := by
  have hmod : ∀ z : Int, FpCanon (z % P) := fun z =>
    ⟨Int.emod_nonneg z (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos z (by unfold P pGoldilocks; decide)⟩
  dsimp only [p3CharPoly]
  exact ⟨hmod _, hmod _, hmod _, p3rh_fpSub_canon _ _, ha.2.1, ha.2.2, ⟨hmod _, hmod _, hmod _⟩⟩

private theorem p3rh_tr_all_canon (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (baseAcc : List ByteArray)
    (hvalid : p3TranscriptValid f0 f2 f7 f3 f8 f1 f9 f5 f6) :
    let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 baseAcc
    tr.alpha.canonical ∧ tr.zeta.canonical ∧ tr.beta0.canonical ∧ tr.beta1.canonical := by
  have hsqEF3 : ∀ dig buf, p3SqueezeEF3Valid dig buf →
      (⟨(p3SqueezeEF3 dig buf).2.2.1, (p3SqueezeEF3 dig buf).2.2.2.1, (p3SqueezeEF3 dig buf).2.2.2.2⟩ : P3EF3).canonical := by
    intro dig buf hv
    unfold p3SqueezeEF3Valid p3FsFpValid at hv
    unfold p3SqueezeEF3; dsimp only at hv ⊢
    have h1 := p3rh_fsWord_nonneg dig buf
    generalize p3FsWord dig buf = r1 at hv h1 ⊢
    have h2 := p3rh_fsWord_nonneg r1.1 r1.2.1
    generalize p3FsWord r1.1 r1.2.1 = r2 at hv h2 ⊢
    have h3 := p3rh_fsWord_nonneg r2.1 r2.2.1
    exact ⟨⟨h1, hv.1⟩, ⟨h2, hv.2.1⟩, ⟨h3, hv.2.2⟩⟩
  unfold p3TranscriptValid at hvalid
  unfold p3TranscriptEval; dsimp only at hvalid ⊢
  exact ⟨hsqEF3 _ _ hvalid.2.2.1, hsqEF3 _ _ hvalid.2.2.2.1,
         hsqEF3 _ _ hvalid.2.2.2.2.2.1, hsqEF3 _ _ hvalid.2.2.2.2.2.2.2.1⟩

private theorem p3rh_prefix_size_le (outs : Array TxOutput) (k : Nat) (hk : k ≤ outs.size)
    (htot : (serializeOutputsVm outs).size ≤ 10000) :
    (serializeOutputsVmPrefix outs k).size ≤ 10000 := by
  have hmono : ∀ a b, a ≤ b → (serializeOutputsVmPrefix outs a).size ≤ (serializeOutputsVmPrefix outs b).size := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
    | succ m ih =>
      by_cases h : a = m + 1
      · subst h; exact Nat.le_refl _
      · have hle : a ≤ m := by omega
        have hstep : (serializeOutputsVmPrefix outs m).size ≤ (serializeOutputsVmPrefix outs (m + 1)).size := by
          conv => rhs; unfold serializeOutputsVmPrefix
          cases outs[m]? with
          | none => exact Nat.le_refl _
          | some o =>
            change (serializeOutputsVmPrefix outs m).data.size ≤ (serializeOutputsVmPrefix outs m ++ serializeOutputVm o).data.size
            rw [ba_data_append, Array.size_append]; omega
        exact Nat.le_trans (ih hle) hstep
  exact Nat.le_trans (hmono k outs.size hk) htot

/-! ## Loop Lemmas for `fn[1]` (`loop1..loop12`) -/

private theorem p3_fn1_loop1_step (tx : Tx) (idx cs k n : Nat) (o : TxOutput) (acc : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (fn : List (ByteArray × ByteArray))
    (cfg : VmConfig) (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hkLt : k < n) (hnFit : n < 100000)
    (ho : tx.outputs[k]? = some o) (hokO : OkCtxOutput o)
    (haccSz : (acc ++ serializeOutputVm o).size ≤ 10000) :
    RunsTo 42
      { ops := p3FnOps_1, ip := 17, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest,
        altStack := alt, controlStack := .loop 16 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 59, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat n = Int.ofNat (k + 1))) ::
                 encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) ::
                 (acc ++ serializeOutputVm o) :: rest,
        altStack := alt, controlStack := .loop 16 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 16 false :: ctrl) = true := by simp [executionIsActive, hact]
  let cat := encodeTokenCategory o.token
  let com := encodeTokenCommitment o.token
  let lb  := o.lockingBytecode
  let v8  := uLeBytes o.valueSatoshis 8
  let c1  := uLeBytes (Int.ofNat cat.size) 1
  let m2  := uLeBytes (Int.ofNat com.size) 2
  let a8  := uLeBytes (outputTokenAmount o) 8
  let l4  := uLeBytes (Int.ofNat lb.size) 4
  have ⟨hfVal, hpVal, hcatLt, hpCat, hcomLt, hpCom, hfAmt, hpAmt, hlbLe, hpLb⟩ := hokO
  have hpadVal : padScriptNum (encodeScriptNum o.valueSatoshis) 8 = some v8 := by
    dsimp only [v8, uLeBytes]; exact p3rh_pad_some hpVal
  have hpadCat : padScriptNum (encodeScriptNum (Int.ofNat cat.size)) 1 = some c1 := by
    dsimp only [c1, uLeBytes]; exact p3rh_pad_some hpCat
  have hpadCom : padScriptNum (encodeScriptNum (Int.ofNat com.size)) 2 = some m2 := by
    dsimp only [m2, uLeBytes]; exact p3rh_pad_some hpCom
  have hpadAmt : padScriptNum (encodeScriptNum (outputTokenAmount o)) 8 = some a8 := by
    dsimp only [a8, uLeBytes]; exact p3rh_pad_some hpAmt
  have hpadLb  : padScriptNum (encodeScriptNum (Int.ofNat lb.size)) 4 = some l4 := by
    dsimp only [l4, uLeBytes]; exact p3rh_pad_some hpLb
  have hserDef : serializeOutputVm o = ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)) := by
    unfold serializeOutputVm; dsimp only [v8, c1, m2, a8, l4, cat, com, lb]
    simp only [p3rh_ba_append_assoc, Int.ofNat_eq_natCast]
  have hsz_add : ∀ x y : ByteArray, (x ++ y).size = x.size + y.size := fun x y => by
    change (x ++ y).data.size = x.data.size + y.data.size; rw [ba_data_append, Array.size_append]
  have hserSz : ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)).size ≤ 10000 := by
    rw [← hserDef]
    have hle : (serializeOutputVm o).size ≤ (acc ++ serializeOutputVm o).size := by rw [hsz_add]; omega
    omega
  have hserSum : v8.size + c1.size + cat.size + m2.size + com.size + a8.size + l4.size + lb.size ≤ 10000 := by
    simp only [hsz_add] at hserSz; omega
  have hAmtEnc : encodeTokenAmount o.token = encodeScriptNum (outputTokenAmount o) := by
    cases h : o.token with
    | none => simp [encodeTokenAmount, outputTokenAmount, h]; rfl
    | some t => simp [encodeTokenAmount, outputTokenAmount, h]
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))) = 42)
  apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 17 (by decide))
  apply rt_outputValue hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 18 (by decide)) (p3rh_fits_nat k (by omega)) ho
  apply rt_smallInt 8 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 19 (by decide))
  apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 20 (by decide)) (fitsNum_small 8 (by decide)) (by decide) hfVal hpadVal
  apply rt_over hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 21 (by decide))
  apply rt_outputTokenCategory hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 22 (by decide)) (p3rh_fits_nat k (by omega)) ho
  apply rt_size hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 23 (by decide))
  apply rt_smallInt 1 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 24 (by decide))
  apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 25 (by decide)) (fitsNum_small 1 (by decide)) (by decide) (p3rh_fits_nat cat.size (by omega)) hpadCat
  apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 26 (by decide))
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 27 (by decide)) (by change (c1 ++ cat).size ≤ 10000; rw [hsz_add]; omega)
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 28 (by decide)) (by change (v8 ++ (c1 ++ cat)).size ≤ 10000; simp only [hsz_add]; omega)
  apply rt_over hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 29 (by decide))
  apply rt_outputTokenCommitment hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 30 (by decide)) (p3rh_fits_nat k (by omega)) ho (by change com.size ≤ 10000; omega)
  apply rt_size hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 31 (by decide))
  apply rt_smallInt 2 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 32 (by decide))
  apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 33 (by decide)) (fitsNum_small 2 (by decide)) (by decide) (p3rh_fits_nat com.size (by omega)) hpadCom
  apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 34 (by decide))
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 35 (by decide)) (by change (m2 ++ com).size ≤ 10000; rw [hsz_add]; omega)
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 36 (by decide)) (by change ((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)).size ≤ 10000; simp only [hsz_add]; omega)
  apply rt_over hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 37 (by decide))
  apply rt_outputTokenAmount hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 38 (by decide)) (p3rh_fits_nat k (by omega)) ho
  rw [hAmtEnc]
  apply rt_smallInt 8 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 39 (by decide))
  apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 0 (by decide)) (fitsNum_small 8 (by decide)) (by decide) hfAmt hpadAmt
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 1 (by decide)) (by change (((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8).size ≤ 10000; simp only [hsz_add]; omega)
  apply rt_over hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 2 (by decide))
  apply rt_outputBytecode hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 3 (by decide)) (p3rh_fits_nat k (by omega)) ho (by change lb.size ≤ 10000; omega)
  apply rt_size hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 4 (by decide))
  apply rt_smallInt 4 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 5 (by decide))
  apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 6 (by decide)) (fitsNum_small 4 (by decide)) (by decide) (p3rh_fits_nat lb.size (by omega)) hpadLb
  apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 7 (by decide))
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 8 (by decide)) (by change (l4 ++ lb).size ≤ 10000; rw [hsz_add]; omega)
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 9 (by decide)) (by change ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)).size ≤ 10000; omega)
  rw [← hserDef]
  apply rt_smallInt 3 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 10 (by decide))
  apply rt_roll hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 11 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 12 (by decide))
  apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 13 (by decide)) haccSz
  apply rt_rot hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 14 (by decide))
  apply rt_rot hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 15 (by decide))
  apply rt_1add hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 16 (by decide)) (p3rh_fits_nat k (by omega))
    (by rw [show (Int.ofNat k + 1 : Int) = Int.ofNat (k + 1) from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat (k + 1) (by omega))
  rw [show (Int.ofNat k + 1 : Int) = Int.ofNat (k + 1) from by simp only [Int.ofNat_eq_natCast]; omega]
  apply rt_2dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 17 (by decide))
  apply rt_numEq hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 18 (by decide)) (p3rh_fits_nat n (by omega)) (p3rh_fits_nat (k + 1) (by omega))
  exact runsTo_refl _

private theorem p3_fn1_loop1 (tx : Tx) (idx cs : Nat) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (fn : List (ByteArray × ByteArray))
    (cfg : VmConfig) (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (rem k : Nat) (hrem1 : 1 ≤ rem) (hsum : k + rem = tx.outputs.size)
    (hnFit : tx.outputs.size < 100000)
    (hok : ∀ i, i < tx.outputs.size → ∀ o, tx.outputs[i]? = some o → OkCtxOutput o)
    (htot : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    RunsTo (43 * rem)
      { ops := p3FnOps_1, ip := 17, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                 serializeOutputsVmPrefix tx.outputs k :: rest,
        altStack := alt, controlStack := .loop 16 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 60, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tx.outputs.size) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                 serializeOutputsVm tx.outputs :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction rem generalizing k with
  | zero => omega
  | succ r ih =>
    have hkLt : k < tx.outputs.size := by omega
    let o := tx.outputs[k]'hkLt
    have ho : tx.outputs[k]? = some o := by simp [o, hkLt]
    have hokO := hok k hkLt o ho
    have hnextEq : serializeOutputsVmPrefix tx.outputs (k + 1) =
        serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm o := by
      conv => lhs; unfold serializeOutputsVmPrefix
      rw [ho]
    have hnextSz : (serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm o).size ≤ 10000 := by
      rw [← hnextEq]; exact p3rh_prefix_size_le tx.outputs (k + 1) (by omega) htot
    have hstep := p3_fn1_loop1_step tx idx cs k tx.outputs.size o
      (serializeOutputsVmPrefix tx.outputs k) rest alt ctrl fn cfg hcfg hact hkLt hnFit ho hokO hnextSz
    rw [← hnextEq] at hstep
    cases r with
    | zero =>
      have hkEq : k + 1 = tx.outputs.size := by omega
      rw [hkEq] at hstep
      have hserEq : serializeOutputsVmPrefix tx.outputs tx.outputs.size = serializeOutputsVm tx.outputs := rfl
      rw [hserEq] at hstep
      have htb : toBool (encodeBool (decide (Int.ofNat tx.outputs.size = Int.ofNat tx.outputs.size))) = true := by
        rw [decide_eq_true rfl]; decide
      have hexit := runsTo_until_exit
        { ops := p3FnOps_1, ip := 59, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat tx.outputs.size = Int.ofNat tx.outputs.size)) ::
                   encodeScriptNum (Int.ofNat tx.outputs.size) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                   serializeOutputsVm tx.outputs :: rest,
          altStack := alt, controlStack := .loop 16 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        16 ctrl _ _ rfl hact (p3_fn1_lt 59 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c1 19 (by decide))) rfl rfl htb
      have hcomb := runsTo_trans hstep hexit
      exact rt_cast_cost (by omega : 42 + 1 = 43 * 1) hcomb
    | succ r' =>
      have htb : toBool (encodeBool (decide (Int.ofNat tx.outputs.size = Int.ofNat (k + 1)))) = false := by
        rw [decide_eq_false (by intro h; have := Int.ofNat.inj h; omega)]; decide
      have hcont := runsTo_until_continue
        { ops := p3FnOps_1, ip := 59, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat tx.outputs.size = Int.ofNat (k + 1))) ::
                   encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                   serializeOutputsVmPrefix tx.outputs (k + 1) :: rest,
          altStack := alt, controlStack := .loop 16 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        16 ctrl _ _ rfl hact (p3_fn1_lt 59 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c1 19 (by decide))) rfl rfl htb
      have hcomb := runsTo_trans hstep (runsTo_trans hcont (ih (k + 1) (by omega) (by omega)))
      exact rt_cast_cost (by omega : 42 + (1 + 43 * (r' + 1)) = 43 * (r' + 1 + 1)) hcomb


private theorem p3_fn1_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n bound : Nat) (bs : ByteArray) (p m acc : P3EF3) (z2 z1 z0 : ByteArray) (r : List ByteArray)
    (hn1 : 1 ≤ n) (hbMax : bound + n ≤ 100) (hbs : 24 * n ≤ bs.size)
    (hcan : p3Fn1BlocksCanon n bs) (hp : p.canonical) (hm : m.canonical)
    (hacc : 0 ≤ acc.c0 ∧ acc.c0 ≤ bound * P ∧ 0 ≤ acc.c1 ∧ acc.c1 ≤ bound * P ∧ 0 ≤ acc.c2 ∧ acc.c2 ≤ bound * P) :
    let res := p3Fn1AccumEF3 n bs p m acc
    RunsTo (245 * n)
      { ops := p3FnOps_1, ip := 144, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: bs :: pushP3EF3 p (pushP3EF3 m (z2 :: z1 :: z0 :: pushP3EF3 acc r)),
        altStack := alt, controlStack := .loop 143 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 149, codeSep := cs,
        stack := encodeScriptNum 0 :: res.1 :: pushP3EF3 p (pushP3EF3 res.2.1 (z2 :: z1 :: z0 :: pushP3EF3 res.2.2 r)),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 143 false :: ctrl) = true := by simp [executionIsActive, hact]
  dsimp only
  induction n generalizing bound bs m acc with
  | zero => omega
  | succ k ih =>
    have hprodC := p3ef3_mul_canon m (p3UnpackEF3At0 bs)
    have h1P : (↑(bound + 1) : Int) * P = (↑bound : Int) * P + P := by
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]
    have hacc' :
        0 ≤ acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ∧
        acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ∧
        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ∧
        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ≤ ↑(bound + 1) * P := by
      rw [h1P]
      have h00 := hprodC.1.1; have h01 := hprodC.1.2
      have h10 := hprodC.2.1.1; have h11 := hprodC.2.1.2
      have h20 := hprodC.2.2.1; have h21 := hprodC.2.2.2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hstep : RunsTo 244
        { ops := p3FnOps_1, ip := 144, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: bs :: pushP3EF3 p (pushP3EF3 m (z2 :: z1 :: z0 :: pushP3EF3 acc r)),
          altStack := alt, controlStack := .loop 143 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 148, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: bs.extract 24 bs.size ::
                   pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (z2 :: z1 :: z0 :: pushP3EF3
                     ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                      acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                      acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
          altStack := alt, controlStack := .loop 143 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 240) + (1 + (1 + 0))) = 244)
      apply rt_push (.direct 1) p3FnId_27 hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 24 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn27 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 25 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_27) decode_p3FnBody_27
        ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat (k + 1), bs, p, m, z2, z1, z0, acc, r,
         by omega, hcan.1, hp, hm,
         p3rh_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat k (by omega),
         p3rh_fits_mulP (by omega) hacc.1 hacc.2.1,
         p3rh_fits_mulP (by omega) hacc.2.2.1 hacc.2.2.2.1,
         p3rh_fits_mulP (by omega) hacc.2.2.2.2.1 hacc.2.2.2.2.2,
         p3rh_fits_mulP (by omega) hacc'.1 hacc'.2.1,
         p3rh_fits_mulP (by omega) hacc'.2.2.1 hacc'.2.2.2.1,
         p3rh_fits_mulP (by omega) hacc'.2.2.2.2.1 hacc'.2.2.2.2.2,
         rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 26 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 27 (by decide)) (p3rh_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 244 + 1 = 245 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 148, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: bs.extract 24 bs.size ::
                   pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (z2 :: z1 :: z0 :: pushP3EF3
                     ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                      acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                      acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
          altStack := alt, controlStack := .loop 143 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        143 ctrl _ _ rfl hact (p3_fn1_lt 148 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 28 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have hrem : 24 * (k' + 1) ≤ (bs.extract 24 bs.size).size := by
        rw [ba_size_extract _ _ _ (by omega)]; omega
      apply rt_cast_cost (by omega : 244 + (1 + 245 * (k' + 1)) = 245 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 148, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: bs.extract 24 bs.size ::
                     pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (z2 :: z1 :: z0 :: pushP3EF3
                       ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
            altStack := alt, controlStack := .loop 143 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          143 ctrl _ _ rfl hact (p3_fn1_lt 148 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 28 (by decide))) rfl rfl (p3rh_not_succ_toBool k'))
        (ih (bound + 1) (bs.extract 24 bs.size) (P3EF3.mul m p) _ (by omega) (by omega) hrem hcan.2 (p3ef3_mul_canon m p) hacc'))


private theorem p3_fn1_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n bound : Nat) (bs : ByteArray) (p m acc : P3EF3) (r : List ByteArray)
    (hn1 : 1 ≤ n) (hbMax : bound + n ≤ 100) (hbs : 24 * n ≤ bs.size)
    (hcan : p3Fn1BlocksCanon n bs) (hp : p.canonical) (hm : m.canonical)
    (hacc : 0 ≤ acc.c0 ∧ acc.c0 ≤ bound * P ∧ 0 ≤ acc.c1 ∧ acc.c1 ≤ bound * P ∧ 0 ≤ acc.c2 ∧ acc.c2 ≤ bound * P) :
    let res := p3Fn1AccumEF3 n bs p m acc
    RunsTo (235 * n)
      { ops := p3FnOps_1, ip := 152, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: bs :: pushP3EF3 p (pushP3EF3 m (pushP3EF3 acc r)),
        altStack := alt, controlStack := .loop 151 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 157, codeSep := cs,
        stack := encodeScriptNum 0 :: res.1 :: pushP3EF3 p (pushP3EF3 res.2.1 (pushP3EF3 res.2.2 r)),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 151 false :: ctrl) = true := by simp [executionIsActive, hact]
  dsimp only
  induction n generalizing bound bs m acc with
  | zero => omega
  | succ k ih =>
    have hprodC := p3ef3_mul_canon m (p3UnpackEF3At0 bs)
    have h1P : (↑(bound + 1) : Int) * P = (↑bound : Int) * P + P := by
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]
    have hacc' :
        0 ≤ acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ∧
        acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ∧
        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ∧
        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ≤ ↑(bound + 1) * P := by
      rw [h1P]
      have h00 := hprodC.1.1; have h01 := hprodC.1.2
      have h10 := hprodC.2.1.1; have h11 := hprodC.2.1.2
      have h20 := hprodC.2.2.1; have h21 := hprodC.2.2.2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hstep : RunsTo 234
        { ops := p3FnOps_1, ip := 152, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: bs :: pushP3EF3 p (pushP3EF3 m (pushP3EF3 acc r)),
          altStack := alt, controlStack := .loop 151 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 156, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: bs.extract 24 bs.size ::
                   pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (pushP3EF3
                     ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                      acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                      acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
          altStack := alt, controlStack := .loop 151 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 230) + (1 + (1 + 0))) = 234)
      apply rt_push (.direct 1) p3FnId_38 hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 32 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn38 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 33 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_38) decode_p3FnBody_38
        ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat (k + 1), bs, p, m, acc, r,
         by omega, hcan.1, hp, hm,
         p3rh_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat k (by omega),
         p3rh_fits_mulP (by omega) hacc.1 hacc.2.1,
         p3rh_fits_mulP (by omega) hacc.2.2.1 hacc.2.2.2.1,
         p3rh_fits_mulP (by omega) hacc.2.2.2.2.1 hacc.2.2.2.2.2,
         p3rh_fits_mulP (by omega) hacc'.1 hacc'.2.1,
         p3rh_fits_mulP (by omega) hacc'.2.2.1 hacc'.2.2.2.1,
         p3rh_fits_mulP (by omega) hacc'.2.2.2.2.1 hacc'.2.2.2.2.2,
         rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 34 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 35 (by decide)) (p3rh_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 234 + 1 = 235 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 156, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: bs.extract 24 bs.size ::
                   pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (pushP3EF3
                     ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                      acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                      acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
          altStack := alt, controlStack := .loop 151 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        151 ctrl _ _ rfl hact (p3_fn1_lt 156 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 36 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have hrem : 24 * (k' + 1) ≤ (bs.extract 24 bs.size).size := by
        rw [ba_size_extract _ _ _ (by omega)]; omega
      apply rt_cast_cost (by omega : 234 + (1 + 235 * (k' + 1)) = 235 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 156, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: bs.extract 24 bs.size ::
                     pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (pushP3EF3
                       ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
            altStack := alt, controlStack := .loop 151 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          151 ctrl _ _ rfl hact (p3_fn1_lt 156 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 36 (by decide))) rfl rfl (p3rh_not_succ_toBool k'))
        (ih (bound + 1) (bs.extract 24 bs.size) (P3EF3.mul m p) _ (by omega) (by omega) hrem hcan.2 (p3ef3_mul_canon m p) hacc'))


private theorem p3_fn1_loop4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n bound : Nat) (bs : ByteArray) (p m acc : P3EF3) (z2 z1 z0 : ByteArray) (r : List ByteArray)
    (hn1 : 1 ≤ n) (hbMax : bound + n ≤ 100) (hbs : 24 * n ≤ bs.size)
    (hcan : p3Fn1BlocksCanon n bs) (hp : p.canonical) (hm : m.canonical)
    (hacc : 0 ≤ acc.c0 ∧ acc.c0 ≤ bound * P ∧ 0 ≤ acc.c1 ∧ acc.c1 ≤ bound * P ∧ 0 ≤ acc.c2 ∧ acc.c2 ≤ bound * P) :
    let res := p3Fn1AccumEF3 n bs p m acc
    RunsTo (245 * n)
      { ops := p3FnOps_1, ip := 160, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: bs :: pushP3EF3 p (pushP3EF3 m (z2 :: z1 :: z0 :: pushP3EF3 acc r)),
        altStack := alt, controlStack := .loop 159 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 165, codeSep := cs,
        stack := encodeScriptNum 0 :: res.1 :: pushP3EF3 p (pushP3EF3 res.2.1 (z2 :: z1 :: z0 :: pushP3EF3 res.2.2 r)),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 159 false :: ctrl) = true := by simp [executionIsActive, hact]
  dsimp only
  induction n generalizing bound bs m acc with
  | zero => omega
  | succ k ih =>
    have hprodC := p3ef3_mul_canon m (p3UnpackEF3At0 bs)
    have h1P : (↑(bound + 1) : Int) * P = (↑bound : Int) * P + P := by
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]
    have hacc' :
        0 ≤ acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ∧
        acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ∧
        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1 ≤ ↑(bound + 1) * P ∧
        0 ≤ acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ∧
        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2 ≤ ↑(bound + 1) * P := by
      rw [h1P]
      have h00 := hprodC.1.1; have h01 := hprodC.1.2
      have h10 := hprodC.2.1.1; have h11 := hprodC.2.1.2
      have h20 := hprodC.2.2.1; have h21 := hprodC.2.2.2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hstep : RunsTo 244
        { ops := p3FnOps_1, ip := 160, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: bs :: pushP3EF3 p (pushP3EF3 m (z2 :: z1 :: z0 :: pushP3EF3 acc r)),
          altStack := alt, controlStack := .loop 159 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 164, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: bs.extract 24 bs.size ::
                   pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (z2 :: z1 :: z0 :: pushP3EF3
                     ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                      acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                      acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
          altStack := alt, controlStack := .loop 159 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 240) + (1 + (1 + 0))) = 244)
      apply rt_push (.direct 1) p3FnId_27 hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 0 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn27 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 1 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_27) decode_p3FnBody_27
        ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat (k + 1), bs, p, m, z2, z1, z0, acc, r,
         by omega, hcan.1, hp, hm,
         p3rh_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat k (by omega),
         p3rh_fits_mulP (by omega) hacc.1 hacc.2.1,
         p3rh_fits_mulP (by omega) hacc.2.2.1 hacc.2.2.2.1,
         p3rh_fits_mulP (by omega) hacc.2.2.2.2.1 hacc.2.2.2.2.2,
         p3rh_fits_mulP (by omega) hacc'.1 hacc'.2.1,
         p3rh_fits_mulP (by omega) hacc'.2.2.1 hacc'.2.2.2.1,
         p3rh_fits_mulP (by omega) hacc'.2.2.2.2.1 hacc'.2.2.2.2.2,
         rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 2 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 3 (by decide)) (p3rh_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 244 + 1 = 245 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 164, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: bs.extract 24 bs.size ::
                   pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (z2 :: z1 :: z0 :: pushP3EF3
                     ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                      acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                      acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
          altStack := alt, controlStack := .loop 159 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        159 ctrl _ _ rfl hact (p3_fn1_lt 164 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c4 4 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have hrem : 24 * (k' + 1) ≤ (bs.extract 24 bs.size).size := by
        rw [ba_size_extract _ _ _ (by omega)]; omega
      apply rt_cast_cost (by omega : 244 + (1 + 245 * (k' + 1)) = 245 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 164, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: bs.extract 24 bs.size ::
                     pushP3EF3 p (pushP3EF3 (P3EF3.mul m p) (z2 :: z1 :: z0 :: pushP3EF3
                       ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c0,
                        acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c1,
                        acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 bs)).c2⟩ r)),
            altStack := alt, controlStack := .loop 159 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          159 ctrl _ _ rfl hact (p3_fn1_lt 164 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c4 4 (by decide))) rfl rfl (p3rh_not_succ_toBool k'))
        (ih (bound + 1) (bs.extract 24 bs.size) (P3EF3.mul m p) _ (by omega) (by omega) hrem hcan.2 (p3ef3_mul_canon m p) hacc'))


private theorem p3_fn1_loop5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (qs : List Int) (buf : ByteArray) (mid rest : List ByteArray)
    (h1 : 1 ≤ qs.length) (hmax : qs.length ≤ 32) (hmid : mid.length = 24)
    (hbuf : buf.size + 3 * qs.length ≤ 10000)
    (hqB : ∀ q ∈ qs, 0 ≤ q ∧ q < 8388608) :
    RunsTo (14 * qs.length)
      { ops := p3FnOps_1, ip := 174, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat qs.length) :: buf :: (mid ++ qs.reverse.map encodeScriptNum ++ rest),
        altStack := alt, controlStack := .loop 173 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 188, codeSep := cs,
        stack := encodeScriptNum 0 :: p3Fn1PackQ qs buf :: (mid ++ rest),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 173 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction qs generalizing buf with
  | nil => simp at h1
  | cons q qs' ih =>
    simp only [List.length_cons] at hmax hbuf ⊢
    have hq := hqB q (by simp)
    have hq0 := hq.1; have hq1 := hq.2
    have hpad : padScriptNum (encodeScriptNum q) 3 = some (uLeBytes q 3) := by
      have hqNat : q = Int.ofNat q.toNat := by rw [Int.ofNat_eq_natCast]; exact (Int.toNat_of_nonneg hq0).symm
      rw [hqNat]; unfold uLeBytes; exact p3rh_pad_some (p3rh_pad_u24 q.toNat (by omega))
    have huSz : (uLeBytes q 3).size = 3 := p3rh_pad_size hpad
    have hcatSz : (buf ++ uLeBytes q 3).size = buf.size + 3 := by
      change (buf ++ uLeBytes q 3).data.size = buf.data.size + 3
      rw [ba_data_append, Array.size_append]; change buf.size + (uLeBytes q 3).size = buf.size + 3; omega
    have hrm : removeAt (qs'.length + 1 + 25)
        (encodeScriptNum (Int.ofNat (qs'.length + 1)) :: buf :: (mid ++ (q :: qs').reverse.map encodeScriptNum ++ rest)) =
        some (encodeScriptNum q,
          encodeScriptNum (Int.ofNat (qs'.length + 1)) :: buf :: (mid ++ qs'.reverse.map encodeScriptNum ++ rest)) := by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      have h := p3rh_rem_app
        (encodeScriptNum (Int.ofNat (qs'.length + 1)) :: buf :: (mid ++ qs'.reverse.map encodeScriptNum))
        (encodeScriptNum q :: rest) 0 (encodeScriptNum q) rest rfl
      rw [show (encodeScriptNum (Int.ofNat (qs'.length + 1)) :: buf :: (mid ++ qs'.reverse.map encodeScriptNum)).length + 0 =
          qs'.length + 1 + 25 from by simp only [List.length_cons, List.length_append, List.length_map, List.length_reverse, hmid]; omega] at h
      simpa [List.append_assoc] using h
    have hstep : RunsTo 13
        { ops := p3FnOps_1, ip := 174, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (qs'.length + 1)) :: buf :: (mid ++ (q :: qs').reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop 173 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 187, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat qs'.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat qs'.length) :: (buf ++ uLeBytes q 3) ::
                   (mid ++ qs'.reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop 173 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) = 13)
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 14 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 15 (by decide)) (by decide) (by decide)
      rw [p3rh_enc_25]
      apply rt_add hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 16 (by decide)) (p3rh_fits_nat _ (by omega)) (fitsNum_small 25 (by decide))
        (by rw [p3rh_add_nat]; exact p3rh_fits_nat _ (by omega))
      rw [p3rh_add_nat]
      apply rt_roll hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 17 (by decide)) (p3rh_fits_nat _ (by omega)) (item := encodeScriptNum q)
        (r' := encodeScriptNum (Int.ofNat (qs'.length + 1)) :: buf :: (mid ++ qs'.reverse.map encodeScriptNum ++ rest)) hrm
      apply rt_smallInt 3 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 18 (by decide))
      apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 19 (by decide)) (fitsNum_small 3 (by decide)) (by decide)
        (fitsNum_of_nonneg_lt hq.1 (by omega : q < (256 ^ 4 : Int)) (by decide)) hpad
      apply rt_rot hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 20 (by decide))
      apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 21 (by decide))
      apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 22 (by decide)) (by change (buf ++ uLeBytes q 3).size ≤ 10000; omega)
      apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 23 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 24 (by decide)) (p3rh_fits_nat _ (by omega))
        (by rw [show (Int.ofNat (qs'.length + 1) - 1 : Int) = Int.ofNat qs'.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat _ (by omega))
      rw [show (Int.ofNat (qs'.length + 1) - 1 : Int) = Int.ofNat qs'.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 25 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 26 (by decide)) (p3rh_fits_nat _ (by omega))
      exact runsTo_refl _
    cases qs' with
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.append_nil] at hstep
      apply rt_cast_cost (by omega : 13 + 1 = 14 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 187, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: (buf ++ uLeBytes q 3) :: (mid ++ rest),
          altStack := alt, controlStack := .loop 173 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        173 ctrl _ _ rfl hact (p3_fn1_lt 187 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c4 27 (by decide))) rfl rfl toBool_one_true)
    | cons q' qs'' =>
      have htb := p3rh_not_succ_toBool qs''.length
      apply rt_cast_cost (by omega : 13 + (1 + 14 * (qs''.length + 1)) = 14 * (qs''.length + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 187, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (qs''.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (qs''.length + 1)) :: (buf ++ uLeBytes q 3) ::
                     (mid ++ (q' :: qs'').reverse.map encodeScriptNum ++ rest),
            altStack := alt, controlStack := .loop 173 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          173 ctrl _ _ rfl hact (p3_fn1_lt 187 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c4 27 (by decide))) rfl rfl htb)
        (ih (buf ++ uLeBytes q 3) (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)
          (by simp only [List.length_cons] at hbuf ⊢; omega)
          (fun x hx => hqB x (List.mem_cons_of_mem q hx))))

private theorem p3_fn1_loop6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (xs : List Int) (buf : ByteArray) (rest : List ByteArray)
    (h1 : 1 ≤ xs.length) (hmax : xs.length ≤ 64)
    (hbuf : buf.size + 8 * xs.length ≤ 10000)
    (hxB : ∀ x ∈ xs, 0 ≤ x ∧ FitsNum x) :
    RunsTo (18 * xs.length)
      { ops := p3FnOps_1, ip := 191, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat xs.length) :: buf :: (xs.reverse.map encodeScriptNum ++ rest),
        altStack := alt, controlStack := .loop 190 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 209, codeSep := cs,
        stack := encodeScriptNum 0 :: p3Fn1PackFp xs buf :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 190 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hPPos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hPNe : P ≠ 0 := by omega
  have hPFits : FitsNum P := fitsNum_of_nonneg_lt (by omega) (by unfold P pGoldilocks; decide : P < (256 ^ 9 : Int)) (by decide)
  induction xs generalizing buf with
  | nil => simp at h1
  | cons x xs' ih =>
    simp only [List.length_cons] at hmax hbuf ⊢
    have hx := hxB x (by simp)
    have hxmC : FpCanon (x % P) := ⟨Int.emod_nonneg x hPNe, Int.emod_lt_of_pos x hPPos⟩
    have htmod : Int.tmod x P = x % P := Int.tmod_eq_emod_of_nonneg hx.1
    have hpad : padScriptNum (encodeScriptNum (x % P)) 9 = some (uLeBytes (x % P) 9) := by
      unfold uLeBytes; exact p3rh_pad_some (p3rh_pad_fp9 hxmC)
    have hu9 : (uLeBytes (x % P) 9).size = 9 := p3rh_pad_size hpad
    have hu8 : ((uLeBytes (x % P) 9).extract 0 8).size = 8 := by rw [ba_size_extract _ _ _ (by decide), hu9]; decide
    have hcatSz : (buf ++ (uLeBytes (x % P) 9).extract 0 8).size = buf.size + 8 := by
      change (buf ++ (uLeBytes (x % P) 9).extract 0 8).data.size = buf.data.size + 8
      rw [ba_data_append, Array.size_append]; change buf.size + ((uLeBytes (x % P) 9).extract 0 8).size = buf.size + 8; omega
    have hrm : removeAt (xs'.length + 1 + 1)
        (encodeScriptNum (Int.ofNat (xs'.length + 1)) :: buf :: ((x :: xs').reverse.map encodeScriptNum ++ rest)) =
        some (encodeScriptNum x,
          encodeScriptNum (Int.ofNat (xs'.length + 1)) :: buf :: (xs'.reverse.map encodeScriptNum ++ rest)) := by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      have h := p3rh_rem_app
        (encodeScriptNum (Int.ofNat (xs'.length + 1)) :: buf :: xs'.reverse.map encodeScriptNum)
        (encodeScriptNum x :: rest) 0 (encodeScriptNum x) rest rfl
      rw [show (encodeScriptNum (Int.ofNat (xs'.length + 1)) :: buf :: xs'.reverse.map encodeScriptNum).length + 0 =
          xs'.length + 1 + 1 from by simp only [List.length_cons, List.length_map, List.length_reverse]] at h
      simpa [List.append_assoc] using h
    have hstep : RunsTo 17
        { ops := p3FnOps_1, ip := 191, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (xs'.length + 1)) :: buf :: ((x :: xs').reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop 190 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 208, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat xs'.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat xs'.length) :: (buf ++ (uLeBytes (x % P) 9).extract 0 8) ::
                   (xs'.reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop 190 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))) = 17)
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 31 (by decide))
      apply rt_1add hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 32 (by decide)) (p3rh_fits_nat _ (by omega))
        (by rw [show (Int.ofNat (xs'.length + 1) + 1 : Int) = Int.ofNat (xs'.length + 1 + 1) from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat _ (by omega))
      rw [show (Int.ofNat (xs'.length + 1) + 1 : Int) = Int.ofNat (xs'.length + 1 + 1) from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_roll hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 33 (by decide)) (p3rh_fits_nat _ (by omega)) (item := encodeScriptNum x)
        (r' := encodeScriptNum (Int.ofNat (xs'.length + 1)) :: buf :: (xs'.reverse.map encodeScriptNum ++ rest)) hrm
      apply rt_push (.direct 9) _ hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 34 (by decide)) (by decide) (by decide)
      rw [p3rh_enc_P]
      apply rt_mod hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 35 (by decide)) hx.2 hPFits hPNe (by rw [htmod]; exact p3rh_fits_fp hxmC)
      rw [htmod]
      apply rt_smallInt 9 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 36 (by decide))
      apply rt_num2bin hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 37 (by decide)) (fitsNum_small 9 (by decide)) (by decide) (p3rh_fits_fp hxmC) hpad
      apply rt_smallInt 8 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 38 (by decide))
      apply rt_split hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 39 (by decide)) (fitsNum_small 8 (by decide)) (by change 8 ≤ (uLeBytes (x % P) 9).size; omega)
      apply rt_drop hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 0 (by decide))
      apply rt_rot hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 1 (by decide))
      apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 2 (by decide))
      apply rt_cat hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 3 (by decide)) (by change (buf ++ (uLeBytes (x % P) 9).extract 0 8).size ≤ 10000; omega)
      apply rt_swap hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 4 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 5 (by decide)) (p3rh_fits_nat _ (by omega))
        (by rw [show (Int.ofNat (xs'.length + 1) - 1 : Int) = Int.ofNat xs'.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat _ (by omega))
      rw [show (Int.ofNat (xs'.length + 1) - 1 : Int) = Int.ofNat xs'.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 6 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 7 (by decide)) (p3rh_fits_nat _ (by omega))
      exact runsTo_refl _
    cases xs' with
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hstep
      apply rt_cast_cost (by omega : 17 + 1 = 18 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 208, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: (buf ++ (uLeBytes (x % P) 9).extract 0 8) :: rest,
          altStack := alt, controlStack := .loop 190 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        190 ctrl _ _ rfl hact (p3_fn1_lt 208 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c5 8 (by decide))) rfl rfl toBool_one_true)
    | cons x' xs'' =>
      have htb := p3rh_not_succ_toBool xs''.length
      apply rt_cast_cost (by omega : 17 + (1 + 18 * (xs''.length + 1)) = 18 * (xs''.length + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 208, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (xs''.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (xs''.length + 1)) :: (buf ++ (uLeBytes (x % P) 9).extract 0 8) ::
                     ((x' :: xs'').reverse.map encodeScriptNum ++ rest),
            altStack := alt, controlStack := .loop 190 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          190 ctrl _ _ rfl hact (p3_fn1_lt 208 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c5 8 (by decide))) rfl rfl htb)
        (ih (buf ++ (uLeBytes (x % P) 9).extract 0 8) (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)
          (by simp only [List.length_cons] at hbuf ⊢; omega)
          (fun y hy => hxB y (List.mem_cons_of_mem x hy))))

private theorem p3_fn1_loop7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n : Nat) (m c : P3EF3) (r : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 16) (hm : m.canonical) (hc : c.canonical) :
    let res := p3Fn1Loop7 n m c
    RunsTo (182 * n)
      { ops := p3FnOps_1, ip := 324, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: pushP3EF3 m (pushP3EF3 c r),
        altStack := alt, controlStack := .loop 323 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 329, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 res.1 (pushP3EF3 res.2 r),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 323 false :: ctrl) = true := by simp [executionIsActive, hact]
  dsimp only
  induction n generalizing m c with
  | zero => omega
  | succ k ih =>
    have hstep : RunsTo 181
        { ops := p3FnOps_1, ip := 324, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: pushP3EF3 m (pushP3EF3 c r),
          altStack := alt, controlStack := .loop 323 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 328, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) ::
                   pushP3EF3 (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩) (pushP3EF3 (P3EF3.sq c) r),
          altStack := alt, controlStack := .loop 323 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 177) + (1 + (1 + 0))) = 181)
      apply rt_push (.direct 1) p3FnId_28 hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 4 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn28 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 5 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_28) decode_p3FnBody_28
        ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat (k + 1), m, c, r,
         p3rh_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat k (by omega),
         hm, hc, rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 6 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 7 (by decide)) (p3rh_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 181 + 1 = 182 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 328, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 ::
                   pushP3EF3 (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩) (pushP3EF3 (P3EF3.sq c) r),
          altStack := alt, controlStack := .loop 323 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        323 ctrl _ _ rfl hact (p3_fn1_lt 328 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c8 8 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 181 + (1 + 182 * (k' + 1)) = 182 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 328, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) ::
                     pushP3EF3 (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩) (pushP3EF3 (P3EF3.sq c) r),
            altStack := alt, controlStack := .loop 323 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          323 ctrl _ _ rfl hact (p3_fn1_lt 328 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c8 8 (by decide))) rfl rfl (p3rh_not_succ_toBool k'))
        (ih _ _ (by omega) (by omega) (p3ef3_mul_canon _ _) (p3ef3_mul_canon _ _)))


private theorem p3_fn1_loop8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (dropXs rest : List ByteArray) (h1 : 1 ≤ dropXs.length) (hmax : dropXs.length ≤ 16) :
    RunsTo (5 * dropXs.length)
      { ops := p3FnOps_1, ip := 369, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat dropXs.length) :: (dropXs ++ rest),
        altStack := alt, controlStack := .loop 368 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 374, codeSep := cs,
        stack := encodeScriptNum 0 :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 368 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction dropXs with
  | nil => simp at h1
  | cons x xs ih =>
    have hstep : RunsTo 4
        { ops := p3FnOps_1, ip := 369, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (xs.length + 1)) :: x :: (xs ++ rest),
          altStack := alt, controlStack := .loop 368 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 373, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat xs.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat xs.length) :: (xs ++ rest),
          altStack := alt, controlStack := .loop 368 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
      apply rt_nip hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 14 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 15 (by decide)) (p3rh_fits_nat (xs.length + 1) (by simp only [List.length_cons] at hmax; omega))
        (by rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat xs.length (by simp only [List.length_cons] at hmax; omega))
      rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 16 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 17 (by decide)) (p3rh_fits_nat xs.length (by simp only [List.length_cons] at hmax; omega))
      exact runsTo_refl _
    cases xs with
    | nil =>
      apply rt_cast_cost (by omega : 4 + 1 = 5 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 373, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 :: rest,
          altStack := alt, controlStack := .loop 368 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        368 ctrl _ _ rfl hact (p3_fn1_lt 373 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c9 18 (by decide))) rfl rfl toBool_one_true)
    | cons y ys =>
      have htb := p3rh_not_succ_toBool ys.length
      apply rt_cast_cost (by omega : 4 + (1 + 5 * (ys.length + 1)) = 5 * (ys.length + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 373, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (ys.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (ys.length + 1)) :: y :: (ys ++ rest),
            altStack := alt, controlStack := .loop 368 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          368 ctrl _ _ rfl hact (p3_fn1_lt 373 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c9 18 (by decide))) rfl rfl htb)
        (ih (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)))


private theorem p3_fn1_loop9 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (dropXs rest : List ByteArray) (h1 : 1 ≤ dropXs.length) (hmax : dropXs.length ≤ 128) :
    RunsTo (5 * dropXs.length)
      { ops := p3FnOps_1, ip := 383, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat dropXs.length) :: (dropXs ++ rest),
        altStack := alt, controlStack := .loop 382 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 388, codeSep := cs,
        stack := encodeScriptNum 0 :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 382 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction dropXs with
  | nil => simp at h1
  | cons x xs ih =>
    have hstep : RunsTo 4
        { ops := p3FnOps_1, ip := 383, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (xs.length + 1)) :: x :: (xs ++ rest),
          altStack := alt, controlStack := .loop 382 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 387, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat xs.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat xs.length) :: (xs ++ rest),
          altStack := alt, controlStack := .loop 382 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
      apply rt_nip hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 8 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 9 (by decide)) (p3rh_fits_nat (xs.length + 1) (by simp only [List.length_cons] at hmax; omega))
        (by rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat xs.length (by simp only [List.length_cons] at hmax; omega))
      rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 10 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 11 (by decide)) (p3rh_fits_nat xs.length (by simp only [List.length_cons] at hmax; omega))
      exact runsTo_refl _
    cases xs with
    | nil =>
      apply rt_cast_cost (by omega : 4 + 1 = 5 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 387, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 :: rest,
          altStack := alt, controlStack := .loop 382 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        382 ctrl _ _ rfl hact (p3_fn1_lt 387 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c10 12 (by decide))) rfl rfl toBool_one_true)
    | cons y ys =>
      have htb := p3rh_not_succ_toBool ys.length
      apply rt_cast_cost (by omega : 4 + (1 + 5 * (ys.length + 1)) = 5 * (ys.length + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 387, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (ys.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (ys.length + 1)) :: y :: (ys ++ rest),
            altStack := alt, controlStack := .loop 382 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          382 ctrl _ _ rfl hact (p3_fn1_lt 387 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c10 12 (by decide))) rfl rfl htb)
        (ih (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)))


private theorem p3_fn1_loop10 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n : Nat) (z : P3EF3) (g : Int) (acc : P3EF3) (r : List ByteArray) (ps : List P3EF3) (altRest : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 16) (hz : z.canonical) (hg : FpCanon g) (hacc : acc.canonical) :
    let res := p3Fn1Loop10 n z g acc ps
    RunsTo (153 * n)
      { ops := p3FnOps_1, ip := 418, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: pushP3EF3 z (encodeScriptNum g :: pushP3EF3 acc r),
        altStack := pushP3EF3List ps altRest, controlStack := .loop 417 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 423, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 z (encodeScriptNum res.1 :: pushP3EF3 res.2.1 r),
        altStack := pushP3EF3List res.2.2 altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 417 false :: ctrl) = true := by simp [executionIsActive, hact]
  dsimp only
  induction n generalizing g acc ps with
  | zero => omega
  | succ k ih =>
    have hg' : FpCanon (fpMul g p3Fn17Step) := by
      unfold fpMul; exact ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
    have hstep : RunsTo 152
        { ops := p3FnOps_1, ip := 418, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: pushP3EF3 z (encodeScriptNum g :: pushP3EF3 acc r),
          altStack := pushP3EF3List ps altRest, controlStack := .loop 417 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 422, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: pushP3EF3 z
                     (encodeScriptNum (fpMul g p3Fn17Step) :: pushP3EF3 (P3EF3.mul acc (p3Fn17Factor z g)) r),
          altStack := pushP3EF3List (acc :: ps) altRest, controlStack := .loop 417 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 148) + (1 + (1 + 0))) = 152)
      apply rt_push (.direct 1) p3FnId_17 hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn17 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 4 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_17) decode_p3FnBody_17
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat (k + 1), z, g, acc, r,
         p3rh_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat k (by omega),
         hz, hg, hacc, rfl, rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 5 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 6 (by decide)) (p3rh_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 152 + 1 = 153 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_1, ip := 422, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: pushP3EF3 z
                     (encodeScriptNum (fpMul g p3Fn17Step) :: pushP3EF3 (P3EF3.mul acc (p3Fn17Factor z g)) r),
          altStack := pushP3EF3List (acc :: ps) altRest, controlStack := .loop 417 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        417 ctrl _ _ rfl hact (p3_fn1_lt 422 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c11 7 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 152 + (1 + 153 * (k' + 1)) = 153 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_1, ip := 422, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: pushP3EF3 z
                       (encodeScriptNum (fpMul g p3Fn17Step) :: pushP3EF3 (P3EF3.mul acc (p3Fn17Factor z g)) r),
            altStack := pushP3EF3List (acc :: ps) altRest, controlStack := .loop 417 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          417 ctrl _ _ rfl hact (p3_fn1_lt 422 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c11 7 (by decide))) rfl rfl (p3rh_not_succ_toBool k'))
        (ih (fpMul g p3Fn17Step) (P3EF3.mul acc (p3Fn17Factor z g)) (acc :: ps) (by omega) (by omega) hg' (p3ef3_mul_canon _ _)))

private theorem p3_fn1_loop11 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ps : List P3EF3) (bs : ByteArray) (g : Int) (y acc z : P3EF3) (r altRest : List ByteArray)
    (h1 : 1 ≤ ps.length) (hmax : ps.length ≤ 16)
    (hbs : bs.size = 144 * (ps.length - 1) + 72)
    (hg : FpCanon g) (hy : y.canonical) (hacc : acc.canonical) (hz : z.canonical)
    (hps : ∀ p ∈ ps, p.canonical) :
    let res := p3Fn1Loop11 ps bs g y acc z
    RunsTo (477 * ps.length)
      { ops := p3FnOps_1, ip := 453, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat ps.length) :: bs :: encodeScriptNum g ::
                 pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r)),
        altStack := pushP3EF3List ps altRest, controlStack := .loop 452 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 458, codeSep := cs,
        stack := encodeScriptNum 0 :: res.1 :: encodeScriptNum res.2.1 ::
                 pushP3EF3 res.2.2.1 (pushP3EF3 res.2.2.2 (pushP3EF3 z r)),
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
    res.1 = ByteArray.empty := by
  have hact1 : executionIsActive (.loop 452 false :: ctrl) = true := by simp [executionIsActive, hact]
  dsimp only
  induction ps generalizing bs g y acc with
  | nil => simp at h1
  | cons p ps' ih =>
    simp only [List.length_cons] at hmax hbs ⊢
    have hpC : p.canonical := hps p (by simp)
    have h72 : 72 ≤ bs.size := by omega
    have htailSz : (bs.extract 72 bs.size).size = 144 * ps'.length := by
      rw [ba_size_extract _ _ _ (by omega)]; omega
    have htailDisj : (bs.extract 72 bs.size).size = 0 ∨ 72 ≤ (bs.extract 72 bs.size).size := by
      cases ps' with | nil => left; simpa using htailSz | cons _ _ => right; simp only [List.length_cons] at htailSz; omega
    have hg' : FpCanon (fpMul g p3Fn6StepG) := by
      unfold fpMul; exact ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
    have hacc' := p3rh_ef3_add_canon acc (P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple (bs.extract 0 72)))
    have hstep : RunsTo 476
        { ops := p3FnOps_1, ip := 453, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (ps'.length + 1)) :: bs :: encodeScriptNum g ::
                   pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r)),
          altStack := pushP3EF3 p (pushP3EF3List ps' altRest), controlStack := .loop 452 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 457, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat ps'.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat ps'.length) :: p3Fn6NextBuf bs ::
                   encodeScriptNum (fpMul g p3Fn6StepG) ::
                   pushP3EF3 (P3EF3.mul y ⟨fpSub (P3EF3.scale z g).c0 1, (P3EF3.scale z g).c1, (P3EF3.scale z g).c2⟩)
                     (pushP3EF3 (P3EF3.add acc (P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple (bs.extract 0 72)))) (pushP3EF3 z r)),
          altStack := pushP3EF3List ps' altRest, controlStack := .loop 452 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 472) + (1 + (1 + 0))) = 476)
      apply rt_push (.direct 1) p3FnId_6 hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 38 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn6 hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 39 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_6) decode_p3FnBody_6
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat (ps'.length + 1), g, bs, y, acc, z, p, r, pushP3EF3List ps' altRest,
         p3rh_fits_nat (ps'.length + 1) (by omega),
         by rw [show (Int.ofNat (ps'.length + 1) - 1 : Int) = Int.ofNat ps'.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rh_fits_nat ps'.length (by omega),
         hg, hy, hacc, hz, hpC, h72, htailDisj, rfl, rfl, rfl, rfl⟩
      rw [show (Int.ofNat (ps'.length + 1) - 1 : Int) = Int.ofNat ps'.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 0 (by decide))
      apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 1 (by decide)) (p3rh_fits_nat ps'.length (by omega))
      exact runsTo_refl _
    have hstepEq : p3Fn1Loop11 (p :: ps') bs g y acc z =
        p3Fn1Loop11 ps' (p3Fn6NextBuf bs) (fpMul g p3Fn6StepG)
          (P3EF3.mul y ⟨fpSub (P3EF3.scale z g).c0 1, (P3EF3.scale z g).c1, (P3EF3.scale z g).c2⟩)
          (P3EF3.add acc (P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple (bs.extract 0 72)))) z := rfl
    rw [hstepEq]
    generalize hbn : p3Fn6NextBuf bs = bs1
    generalize hgn : fpMul g p3Fn6StepG = g1
    generalize hyn : P3EF3.mul y ⟨fpSub (P3EF3.scale z g).c0 1, (P3EF3.scale z g).c1, (P3EF3.scale z g).c2⟩ = y1
    generalize han : P3EF3.add acc (P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple (bs.extract 0 72))) = acc1
    rw [hbn, hgn, hyn, han] at hstep
    cases ps' with
    | nil =>
      have hnilEq : p3Fn1Loop11 [] bs1 g1 y1 acc1 z = (bs1, g1, y1, acc1) := rfl
      rw [hnilEq]
      have hnb : bs1 = ByteArray.empty := by
        rw [← hbn]; unfold p3Fn6NextBuf; dsimp only
        have hz0 : (bs.extract 72 bs.size).size = 0 := by simpa using htailSz
        simp only [hz0, beq_self_eq_true, ↓reduceIte]
        exact p3_ba_eq_empty_of_size_zero hz0
      have hexit := runsTo_until_exit
        { ops := p3FnOps_1, ip := 457, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: bs1 :: encodeScriptNum g1 ::
                   pushP3EF3 y1 (pushP3EF3 acc1 (pushP3EF3 z r)),
          altStack := altRest, controlStack := .loop 452 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        452 ctrl _ _ rfl hact (p3_fn1_lt 457 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c12 2 (by decide))) rfl rfl toBool_one_true
      exact ⟨rt_cast_cost (by omega : 476 + 1 = 477 * 1) (runsTo_trans hstep hexit), hnb⟩
    | cons p' ps'' =>
      have hnbSz : bs1.size = 144 * ps''.length + 72 := by
        rw [← hbn]; unfold p3Fn6NextBuf; dsimp only
        simp only [List.length_cons] at htailSz
        have hne : ((bs.extract 72 bs.size).size == 0) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [ba_size_extract _ _ _ (by omega)]; omega
      have hih := ih bs1 g1 y1 acc1
        (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)
        (by simp only [List.length_cons, Nat.add_sub_cancel]; exact hnbSz)
        (by rw [← hgn]; exact hg') (by rw [← hyn]; exact p3ef3_mul_canon _ _) (by rw [← han]; exact hacc')
        (fun q hq => hps q (List.mem_cons_of_mem p hq))
      have hcont := runsTo_until_continue
        { ops := p3FnOps_1, ip := 457, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (ps''.length + 1) == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat (ps''.length + 1)) :: bs1 :: encodeScriptNum g1 ::
                   pushP3EF3 y1 (pushP3EF3 acc1 (pushP3EF3 z r)),
          altStack := pushP3EF3List (p' :: ps'') altRest, controlStack := .loop 452 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        452 ctrl _ _ rfl hact (p3_fn1_lt 457 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c12 2 (by decide))) rfl rfl (p3rh_not_succ_toBool ps''.length)
      exact ⟨rt_cast_cost (by omega : 476 + (1 + 477 * (ps''.length + 1)) = 477 * (ps''.length + 1 + 1))
        (runsTo_trans hstep (runsTo_trans hcont hih.1)), hih.2⟩

private theorem p3_fn1_loop12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (s : List ByteArray) (h1 : 1 ≤ s.length) (hmax : s.length ≤ 64) :
    RunsTo (4 * s.length + 2)
      { ops := p3FnOps_1, ip := 556, codeSep := cs,
        stack := s, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 562, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 556 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hbeg := runsTo_begin
    { ops := p3FnOps_1, ip := 556, codeSep := cs, stack := s, altStack := alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn1_lt 556 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c14 21 (by decide)))
  have hdrain : ∀ (l : List ByteArray), 1 ≤ l.length → l.length ≤ 64 →
      RunsTo (4 * l.length)
        { ops := p3FnOps_1, ip := 557, codeSep := cs, stack := l, altStack := alt, controlStack := .loop 556 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_1, ip := 561, codeSep := cs, stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro _ hle
      have hstep : RunsTo 3
          { ops := p3FnOps_1, ip := 557, codeSep := cs, stack := x :: xs, altStack := alt, controlStack := .loop 556 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_1, ip := 560, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat xs.length == 0) = true then 1 else 0) :: xs,
            altStack := alt, controlStack := .loop 556 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
        apply rt_drop hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 22 (by decide))
        apply rt_depth hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 23 (by decide))
        apply rt_not hcfg hact1 (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 24 (by decide)) (p3rh_fits_nat xs.length (by simp only [List.length_cons] at hle; omega))
        exact runsTo_refl _
      cases xs with
      | nil =>
        apply rt_cast_cost (by omega : 3 + 1 = 4 * 1)
        exact runsTo_trans hstep (runsTo_until_exit
          { ops := p3FnOps_1, ip := 560, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: [],
            altStack := alt, controlStack := .loop 556 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          556 ctrl _ _ rfl hact (p3_fn1_lt 560 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c14 25 (by decide))) rfl rfl toBool_one_true)
      | cons y ys =>
        have htb := p3rh_not_succ_toBool ys.length
        apply rt_cast_cost (by omega : 3 + (1 + 4 * (ys.length + 1)) = 4 * (ys.length + 1 + 1))
        exact runsTo_trans hstep (runsTo_trans
          (runsTo_until_continue
            { ops := p3FnOps_1, ip := 560, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat (ys.length + 1) == 0) = true then 1 else 0) :: y :: ys,
              altStack := alt, controlStack := .loop 556 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            556 ctrl _ _ rfl hact (p3_fn1_lt 560 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c14 25 (by decide))) rfl rfl htb)
          (ih (by simp) (by simp only [List.length_cons] at hle ⊢; omega)))
  have hend : RunsTo 1
      { ops := p3FnOps_1, ip := 561, codeSep := cs, stack := [], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 562, codeSep := cs, stack := [encodeScriptNum 1], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + 0 = 1)
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 26 (by decide))
    exact runsTo_refl _
  apply rt_cast_cost (by omega : 1 + (4 * s.length + 1) = 4 * s.length + 2)
  exact runsTo_trans hbeg (runsTo_trans (hdrain s h1 hmax) hend)

/-! ## Modular 4-Phase Certification of `fn[1]` (`ROLE_HEAD`, 562 ops) -/

/-- Phase 1 (`ip=0..104`): verify `DEPTH=1`, `SIZE=9803`, split HEAD, hash tx outputs == `f6`, run transcript `fn[42]`. -/
private theorem p3_fn1_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (h : ByteArray) (hhSz : h.size = 9803)
    (hn1 : 1 ≤ tx.outputs.size) (hnFit : tx.outputs.size < 100000)
    (hokOut : ∀ i, i < tx.outputs.size → ∀ o, tx.outputs[i]? = some o → OkCtxOutput o)
    (hserSz : (serializeOutputsVm tx.outputs).size ≤ 10000)
    (hctxEq :
      let s1 := h.extract 3072 h.size
      let s2 := s1.extract 3072 s1.size
      let s3 := s2.extract 2256 s2.size
      let s4 := s3.extract 1024 s3.size
      let s5 := s4.extract 291 s4.size
      let s6 := s5.extract 32 s5.size
      s6.extract 0 32 = p3Fn1HashOutputs tx.outputs)
    (htrValid :
      let s1 := h.extract 3072 h.size
      let s2 := s1.extract 3072 s1.size
      let s3 := s2.extract 2256 s2.size
      let s4 := s3.extract 1024 s3.size
      let s5 := s4.extract 291 s4.size
      let s6 := s5.extract 32 s5.size
      let s7 := s6.extract 32 s6.size
      let s8 := s7.extract 8 s7.size
      let s9 := s8.extract 8 s8.size
      p3TranscriptValid (h.extract 0 3072) (s2.extract 0 2256) (s7.extract 0 8) (s3.extract 0 1024)
        (s8.extract 0 8) (s1.extract 0 3072) s9 (s5.extract 0 32) (s6.extract 0 32)) :
    let s1 := h.extract 3072 h.size
    let s2 := s1.extract 3072 s1.size
    let s3 := s2.extract 2256 s2.size
    let s4 := s3.extract 1024 s3.size
    let s5 := s4.extract 291 s4.size
    let s6 := s5.extract 32 s5.size
    let s7 := s6.extract 32 s6.size
    let s8 := s7.extract 8 s7.size
    let s9 := s8.extract 8 s8.size
    let f0 := h.extract 0 3072
    let f1 := s1.extract 0 3072
    let f2 := s2.extract 0 2256
    let f3 := s3.extract 0 1024
    let f4 := s4.extract 0 291
    let f5 := s5.extract 0 32
    let f6 := s6.extract 0 32
    let f7 := s7.extract 0 8
    let f8 := s8.extract 0 8
    let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 s9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: [f4]))
    RunsTo (1443 + 43 * tx.outputs.size)
      { ops := p3FnOps_1, ip := 0, codeSep := cs, stack := [h],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 104, codeSep := cs, stack := tr.qStack,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  let s9 := s8.extract 8 s8.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f2 := s2.extract 0 2256
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  let f5 := s5.extract 0 32
  let f6 := s6.extract 0 32
  let f7 := s7.extract 0 8
  let f8 := s8.extract 0 8
  have hs1 : s1.size = 6731 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs5 : s5.size = 88 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs6 : s6.size = 56 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs7 : s7.size = 24 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs8 : s8.size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs9 : s9.size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf0 : f0.size = 3072 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf1 : f1.size = 3072 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf2 : f2.size = 2256 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf3 : f3.size = 1024 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf5 : f5.size = 32 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf6 : f6.size = 32 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf7 : f7.size = 8 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf8 : f8.size = 8 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hpadN : padScriptNum (encodeScriptNum (Int.ofNat tx.outputs.size)) 4 = some (uLeBytes (Int.ofNat tx.outputs.size) 4) := by
    unfold uLeBytes; exact p3rh_pad_some (p3rh_pad_nat_u32 tx.outputs.size (by omega))
  let split10 : List ByteArray := [s9, f8, f7, f6, f5, f4, f3, f2, f1, f0]
  have hp1a : RunsTo 35
      { ops := p3FnOps_1, ip := 0, codeSep := cs, stack := [h],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 17, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                 serializeOutputsVmPrefix tx.outputs 0 :: f6 :: split10,
        altStack := alt, controlStack := .loop 16 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 18) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))) = 35)
    apply rt_depth hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 0 (by decide))
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 1 (by decide))
    apply rt_numEqVerify hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 2 (by decide)) (fitsNum_small 1 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_size hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 3 (by decide))
    rw [show h.data.size = 9803 from hhSz]
    apply rt_push (.direct 2) (ByteArray.mk #[0x4b, 0x26]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 4 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_9803]
    apply rt_numEqVerify hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 5 (by decide)) (fitsNum_small 9803 (by decide)) (fitsNum_small 9803 (by decide)) rfl
    apply rt_push (.direct 1) p3FnId_31 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn31 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 7 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_31) decode_p3FnBody_31
      ⟨hcfg, rfl, rfl, rfl, h, [], hhSz, rfl, rfl⟩
    unfold p3SplitHeadStack
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 8 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 9 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_txOutputCount hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 10 (by decide))
    apply rt_dup hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 11 (by decide))
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 12 (by decide))
    apply rt_num2bin hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 13 (by decide)) (fitsNum_small 4 (by decide)) (by decide)
      (p3rh_fits_nat tx.outputs.size (by omega)) hpadN
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 14 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c0 15 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (p3_fn1_lt 16 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c0 16 (by decide)))
  have hloop1 := p3_fn1_loop1 tx idx cs (f6 :: split10) alt ctrl fn cfg hcfg hact
    tx.outputs.size 0 hn1 (by omega) hnFit hokOut hserSz
  let dig := Sha256.sha256 (serializeOutputsVm tx.outputs)
  have hdigSz : dig.size = 32 := sha256_size _
  let r0 := dig.extract 7 dig.size
  let r1 := r0.extract 7 r0.size
  let r2 := r1.extract 7 r1.size
  have hr0Sz : r0.size = 25 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hr1Sz : r1.size = 18 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hr2Sz : r2.size = 11 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs0Sz : (dig.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hs1Sz : (r0.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hs2Sz : (r1.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hs3Sz : (r2.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hsz_add : ∀ x y : ByteArray, (x ++ y).size = x.size + y.size := fun x y => by
    change (x ++ y).data.size = x.data.size + y.data.size; rw [ba_data_append, Array.size_append]
  have hp1b : RunsTo 1408
      { ops := p3FnOps_1, ip := 60, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tx.outputs.size) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                 serializeOutputsVm tx.outputs :: f6 :: split10,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 104, codeSep := cs,
        stack := (p3TranscriptEval f0 f2 f7 f3 f8 f1 s9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: [f4]))).qStack,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 1364) + (1 + 0))))))))))))))))))))))))))))))))))))))))))) = 1408)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 20 (by decide))
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 21 (by decide))
    apply rt_sha256 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 22 (by decide))
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 23 (by decide))
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 24 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ dig.size; omega)
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 25 (by decide))
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 26 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ r0.size; omega)
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 27 (by decide))
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 28 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ r1.size; omega)
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 29 (by decide))
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 30 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ r2.size; omega)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 31 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 32 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 33 (by decide)) (by change (r2.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 34 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 35 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 36 (by decide)) (by change (r1.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 37 (by decide))
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 38 (by decide)) (by change ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte)).size ≤ 10000; simp only [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c1 39 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 0 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 1 (by decide)) (by change (r0.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 2 (by decide))
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 3 (by decide)) (by change ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte))).size ≤ 10000; simp only [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 4 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 5 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 6 (by decide)) (by change (dig.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 7 (by decide))
    apply rt_cat hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 8 (by decide))
      (by change ((dig.extract 0 7 ++ zeroByte) ++ ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte)))).size ≤ 10000
          simp only [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    have hctx' : f6 = (dig.extract 0 7 ++ zeroByte) ++
        ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte))) := hctxEq
    apply rt_eqVerify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 9 (by decide)) hctx'
    apply rt_smallInt 9 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 10 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 11 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 12 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 13 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 14 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 15 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 16 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 17 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 18 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 19 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 9 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 20 (by decide))
    apply rt_push (.direct 1) p3FnId_42 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn42 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 22 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_42) decode_p3FnBody_42
      ⟨hcfg, htbl, rfl, rfl, rfl, 9, f0, f2, f7, f3, f8, f1, s9, f5, f6, [f4, f1], [f4],
       by decide, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
       hf5, hf6, htrValid, rfl, rfl⟩
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 23 (by decide))
    exact runsTo_refl _
  apply rt_cast_cost (by omega : 35 + (43 * tx.outputs.size + 1408) = 1443 + 43 * tx.outputs.size)
  exact runsTo_trans hp1a (runsTo_trans hloop1 hp1b)

/-- Exact 291-byte public-summary reconstruction checked at `ip=212` of `fn[1]`. -/
def p3Fn1Phase2Eq (qs17 : List Int) (beta1 beta0 zeta : P3EF3) (f2 f4 : ByteArray) : Prop :=
  let cpZ := p3CharPoly zeta
  let cpZG := p3CharPoly (P3EF3.scale zeta p3Fn1ShiftG)
  let r1 := p3Fn1AccumEF3 26 f2 beta0 P3EF3.one ⟨0, 0, 0⟩
  let r2 := p3Fn1AccumEF3 20 r1.1 beta0 r1.2.1 ⟨0, 0, 0⟩
  let r3 := p3Fn1AccumEF3 48 r2.1 beta0 r2.2.1 r1.2.2
  let fp30 : List Int :=
    [beta0.c0, beta0.c1, beta0.c2, beta1.c0, beta1.c1, beta1.c2,
     cpZ.trace, cpZ.minorSum, cpZ.norm, fpSub zeta.c0 cpZ.trace, zeta.c1, zeta.c2,
     cpZ.adj.c0, cpZ.adj.c1, cpZ.adj.c2,
     cpZG.trace, cpZG.minorSum, cpZG.norm, fpSub (P3EF3.scale zeta p3Fn1ShiftG).c0 cpZG.trace,
     (P3EF3.scale zeta p3Fn1ShiftG).c1, (P3EF3.scale zeta p3Fn1ShiftG).c2,
     cpZG.adj.c0, cpZG.adj.c1, cpZG.adj.c2,
     r3.2.2.c0, r3.2.2.c1, r3.2.2.c2, r2.2.2.c0, r2.2.2.c1, r2.2.2.c2]
  p3Fn1PackFp fp30 (p3Fn1PackQ qs17.reverse ByteArray.empty) = f4

/-- Phase 2 (`ip=104..213`): charpolys of `zeta` and `g*zeta`, 94-block EF3 DEEP fold over `f2`,
    reconstruct 291-byte `f4` and verify `f4_rebuilt == f4`. -/
private theorem p3_fn1_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (qs17 : List Int) (beta1 beta0 zeta alpha : P3EF3) (v3 v2 v1 v0 f2 f4 : ByteArray)
    (hqsLen : qs17.length = 17) (hqsB : ∀ q ∈ qs17, 0 ≤ q ∧ q < 8388608)
    (hbeta1C : beta1.canonical) (hbeta0C : beta0.canonical) (hzetaC : zeta.canonical)
    (hf2Sz : f2.size = 2256) (hf2Can : p3Fn1BlocksCanon 94 f2)
    (hf4Eq : p3Fn1Phase2Eq qs17 beta1 beta0 zeta f2 f4) :
    RunsTo 24570
      { ops := p3FnOps_1, ip := 104, codeSep := cs,
        stack := qs17.map encodeScriptNum ++
                 pushP3EF3 beta1 (pushP3EF3 beta0 (pushP3EF3 zeta (pushP3EF3 alpha [v3, v2, v1, v0, f2, f4]))),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 213, codeSep := cs,
        stack := pushP3EF3 zeta (pushP3EF3 alpha [v3, v2, v1, v0, f2]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let tailBase : List ByteArray := pushP3EF3 beta1 (pushP3EF3 beta0 (pushP3EF3 zeta (pushP3EF3 alpha [v3, v2, v1, v0, f2, f4])))
  let s104 : List ByteArray := qs17.map encodeScriptNum ++ tailBase
  let zg := P3EF3.scale zeta p3Fn1ShiftG
  have hzgC : zg.canonical := p3rh_ef3_scale_canon zeta p3Fn1ShiftG
  let cpZ := p3CharPoly zeta
  let cpZG := p3CharPoly zg
  have hcpZ := p3rh_charPoly_canon zeta hzetaC
  have hcpZG := p3rh_charPoly_canon zg hzgC
  let cpZ9 : List ByteArray :=
    pushP3EF3 cpZ.adj [encodeScriptNum zeta.c2, encodeScriptNum zeta.c1, encodeScriptNum (fpSub zeta.c0 cpZ.trace),
      encodeScriptNum cpZ.norm, encodeScriptNum cpZ.minorSum, encodeScriptNum cpZ.trace]
  let cpZG9 : List ByteArray :=
    pushP3EF3 cpZG.adj [encodeScriptNum zg.c2, encodeScriptNum zg.c1, encodeScriptNum (fpSub zg.c0 cpZG.trace),
      encodeScriptNum cpZG.norm, encodeScriptNum cpZG.minorSum, encodeScriptNum cpZG.trace]
  have hp25a : s104[25]? = some (encodeScriptNum zeta.c0) := by
    have h := p3rh_get_app_right (qs17.map encodeScriptNum) tailBase 8 (encodeScriptNum zeta.c0) rfl
    rw [show (qs17.map encodeScriptNum).length + 8 = 25 from by simp [hqsLen]] at h; exact h
  have hp25b : (encodeScriptNum zeta.c0 :: s104)[25]? = some (encodeScriptNum zeta.c1) := by
    have h := p3rh_get_app_right (encodeScriptNum zeta.c0 :: qs17.map encodeScriptNum) tailBase 7 (encodeScriptNum zeta.c1) rfl
    rw [show (encodeScriptNum zeta.c0 :: qs17.map encodeScriptNum).length + 7 = 25 from by simp [hqsLen]] at h; exact h
  have hp25c : (encodeScriptNum zeta.c1 :: encodeScriptNum zeta.c0 :: s104)[25]? = some (encodeScriptNum zeta.c2) := by
    have h := p3rh_get_app_right (encodeScriptNum zeta.c1 :: encodeScriptNum zeta.c0 :: qs17.map encodeScriptNum) tailBase 6 (encodeScriptNum zeta.c2) rfl
    rw [show (encodeScriptNum zeta.c1 :: encodeScriptNum zeta.c0 :: qs17.map encodeScriptNum).length + 6 = 25 from by simp [hqsLen]] at h; exact h
  have hp34a : (cpZ9 ++ s104)[34]? = some (encodeScriptNum zeta.c0) := by
    have h := p3rh_get_app_right (cpZ9 ++ qs17.map encodeScriptNum) tailBase 8 (encodeScriptNum zeta.c0) rfl
    rw [show (cpZ9 ++ qs17.map encodeScriptNum).length + 8 = 34 from by simp [cpZ9, pushP3EF3, hqsLen]] at h
    simpa [List.append_assoc] using h
  have hp34b : (encodeScriptNum zeta.c0 :: (cpZ9 ++ s104))[34]? = some (encodeScriptNum zeta.c1) := by
    have h := p3rh_get_app_right (encodeScriptNum zeta.c0 :: cpZ9 ++ qs17.map encodeScriptNum) tailBase 7 (encodeScriptNum zeta.c1) rfl
    rw [show (encodeScriptNum zeta.c0 :: cpZ9 ++ qs17.map encodeScriptNum).length + 7 = 34 from by simp [cpZ9, pushP3EF3, hqsLen]] at h
    simpa [List.append_assoc] using h
  have hp34c : (encodeScriptNum zeta.c1 :: encodeScriptNum zeta.c0 :: (cpZ9 ++ s104))[34]? = some (encodeScriptNum zeta.c2) := by
    have h := p3rh_get_app_right (encodeScriptNum zeta.c1 :: encodeScriptNum zeta.c0 :: cpZ9 ++ qs17.map encodeScriptNum) tailBase 6 (encodeScriptNum zeta.c2) rfl
    rw [show (encodeScriptNum zeta.c1 :: encodeScriptNum zeta.c0 :: cpZ9 ++ qs17.map encodeScriptNum).length + 6 = 34 from by simp [cpZ9, pushP3EF3, hqsLen]] at h
    simpa [List.append_assoc] using h
  have hp51 : (cpZG9 ++ cpZ9 ++ s104)[51]? = some f2 := by
    have h := p3rh_get_app_right (cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum) tailBase 16 f2 rfl
    rw [show (cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum).length + 16 = 51 from by simp [cpZG9, cpZ9, pushP3EF3, hqsLen]] at h
    simpa [List.append_assoc] using h
  let pre9 : List ByteArray :=
    ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
    ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
    ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: (cpZG9 ++ cpZ9 ++ s104)
  have hp50a : pre9[50]? = some (encodeScriptNum beta0.c0) := by
    have h := p3rh_get_app_right
      (ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum)
      tailBase 5 (encodeScriptNum beta0.c0) rfl
    rw [show (ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum).length + 5 = 50
       from by simp [cpZG9, cpZ9, pushP3EF3, hqsLen]] at h
    simpa [pre9, List.append_assoc] using h
  have hp50b : (encodeScriptNum beta0.c0 :: pre9)[50]? = some (encodeScriptNum beta0.c1) := by
    have h := p3rh_get_app_right
      (encodeScriptNum beta0.c0 :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum)
      tailBase 4 (encodeScriptNum beta0.c1) rfl
    rw [show (encodeScriptNum beta0.c0 :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum).length + 4 = 50
       from by simp [cpZG9, cpZ9, pushP3EF3, hqsLen]] at h
    simpa [pre9, List.append_assoc] using h
  have hp50c : (encodeScriptNum beta0.c1 :: encodeScriptNum beta0.c0 :: pre9)[50]? = some (encodeScriptNum beta0.c2) := by
    have h := p3rh_get_app_right
      (encodeScriptNum beta0.c1 :: encodeScriptNum beta0.c0 :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum)
      tailBase 3 (encodeScriptNum beta0.c2) rfl
    rw [show (encodeScriptNum beta0.c1 :: encodeScriptNum beta0.c0 :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
       ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: f2 :: cpZG9 ++ cpZ9 ++ qs17.map encodeScriptNum).length + 3 = 50
       from by simp [cpZG9, cpZ9, pushP3EF3, hqsLen]] at h
    simpa [pre9, List.append_assoc] using h
  have hscZ := p3rh_scale_pre hzetaC p3rh_consts_canon.1
  let baseAfterCP := cpZG9 ++ cpZ9 ++ s104
  have hp2a : RunsTo 928
      { ops := p3FnOps_1, ip := 104, codeSep := cs, stack := s104,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 144, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 26) :: f2 :: pushP3EF3 beta0 (pushP3EF3 P3EF3.one
                  (encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 0 ::
                   pushP3EF3 ⟨0, 0, 0⟩ baseAfterCP)),
        altStack := alt, controlStack := .loop 143 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 433) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 433) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))) = 928)
    apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 24 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_25]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 25 (by decide)) (fitsNum_small 25 (by decide)) (item := encodeScriptNum zeta.c0) hp25a
    apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 26 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_25]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 27 (by decide)) (fitsNum_small 25 (by decide)) (item := encodeScriptNum zeta.c1) hp25b
    apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 28 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_25]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 29 (by decide)) (fitsNum_small 25 (by decide)) (item := encodeScriptNum zeta.c2) hp25c
    apply rt_push (.direct 1) p3FnId_5 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 31 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_5) decode_p3FnBody_5
      ⟨hcfg, htbl, rfl, rfl, rfl, zeta, s104, hzetaC, rfl, rfl⟩
    change RunsTo _
      { ops := p3FnOps_1, ip := 112, codeSep := cs, stack := cpZ9 ++ s104,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 32 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_34]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 33 (by decide)) (fitsNum_small 34 (by decide)) (item := encodeScriptNum zeta.c0) hp34a
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 34 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_34]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 35 (by decide)) (fitsNum_small 34 (by decide)) (item := encodeScriptNum zeta.c1) hp34b
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 36 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_34]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 37 (by decide)) (fitsNum_small 34 (by decide)) (item := encodeScriptNum zeta.c2) hp34c
    apply rt_push (.direct 9) _ hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 38 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_shiftG]
    apply rt_smallInt 9 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c2 39 (by decide))
    rw [p3rh_enc_9]
    apply rt_invoke cert_p3_fn101 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 0 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
      ⟨hcfg, htbl, rfl, rfl, rfl, zeta, p3Fn1ShiftG, cpZ9 ++ s104,
       hscZ.1, hscZ.2.1, hscZ.2.2.1, hscZ.2.2.2.1, hscZ.2.2.2.2.1, hscZ.2.2.2.2.2.1,
       hscZ.2.2.2.2.2.2.1, hscZ.2.2.2.2.2.2.2.1, hscZ.2.2.2.2.2.2.2.2.1, hscZ.2.2.2.2.2.2.2.2.2, rfl, rfl⟩
    apply rt_push (.direct 1) p3FnId_5 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 2 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_5) decode_p3FnBody_5
      ⟨hcfg, htbl, rfl, rfl, rfl, zg, cpZ9 ++ s104, hzgC, rfl, rfl⟩
    change RunsTo _
      { ops := p3FnOps_1, ip := 123, codeSep := cs, stack := cpZG9 ++ cpZ9 ++ s104,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 3 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_51]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 4 (by decide)) (fitsNum_small 51 (by decide)) (item := f2) hp51
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 5 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 6 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 7 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 8 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 9 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 10 (by decide)) (by decide) (by decide)
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 11 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 12 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 13 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 14 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_50]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 15 (by decide)) (fitsNum_small 50 (by decide)) (item := encodeScriptNum beta0.c0) hp50a
    apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 16 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_50]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 17 (by decide)) (fitsNum_small 50 (by decide)) (item := encodeScriptNum beta0.c1) hp50b
    apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 18 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_50]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 19 (by decide)) (fitsNum_small 50 (by decide)) (item := encodeScriptNum beta0.c2) hp50c
    apply rt_smallInt 12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 20 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 21 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 22 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_26]
    exact runsTo_begin _ rfl hact (p3_fn1_lt 143 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 23 (by decide)))
  -- Split 94-block canonicality & buffer sizes across 26 + 20 + 48
  have hcanSplit : ∀ (a b : Nat) (x : ByteArray), 24 * (a + b) ≤ x.size → p3Fn1BlocksCanon (a + b) x →
      p3Fn1BlocksCanon a x ∧ ∀ p m acc, p3Fn1BlocksCanon b (p3Fn1AccumEF3 a x p m acc).1 ∧
        (p3Fn1AccumEF3 a x p m acc).1.size = x.size - 24 * a := by
    intro a b
    induction a with
    | zero => intro x _ hx; rw [Nat.zero_add] at hx; exact ⟨trivial, fun _ _ _ => ⟨hx, by dsimp only [p3Fn1AccumEF3]; omega⟩⟩
    | succ k ih =>
      intro x hxSz hx
      rw [Nat.succ_add] at hx hxSz
      have hx24 : (x.extract 24 x.size).size = x.size - 24 := by
        rw [ba_size_extract _ _ _ (by omega)]; omega
      have r := ih (x.extract 24 x.size) (by omega) hx.2
      refine ⟨⟨hx.1, r.1⟩, fun p m acc => ?_⟩
      dsimp only [p3Fn1AccumEF3]
      have r' := r.2 p (P3EF3.mul m p)
        ⟨acc.c0 + (P3EF3.mul m (p3UnpackEF3At0 x)).c0,
         acc.c1 + (P3EF3.mul m (p3UnpackEF3At0 x)).c1,
         acc.c2 + (P3EF3.mul m (p3UnpackEF3At0 x)).c2⟩
      exact ⟨r'.1, by rw [r'.2, hx24]; omega⟩
  have hsplit1 := hcanSplit 26 68 f2 (by omega) hf2Can
  have honeC : P3EF3.one.canonical := ⟨⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
  have hzeroB : 0 ≤ (0 : Int) ∧ (0 : Int) ≤ Int.ofNat 0 * P ∧ 0 ≤ (0 : Int) ∧ (0 : Int) ≤ Int.ofNat 0 * P ∧ 0 ≤ (0 : Int) ∧ (0 : Int) ≤ Int.ofNat 0 * P := by
    have hP0 : (0 : Int) ≤ P := by unfold P pGoldilocks; decide
    exact ⟨by omega, by simp, by omega, by simp, by omega, by simp⟩
  unfold p3Fn1Phase2Eq at hf4Eq; dsimp only at hf4Eq
  have hloop2 := p3_fn1_loop2 tx idx cfg hcfg fn htbl alt cs ctrl hact
    26 0 f2 beta0 P3EF3.one ⟨0, 0, 0⟩ (encodeScriptNum 0) (encodeScriptNum 0) (encodeScriptNum 0) baseAfterCP
    (by decide) (by decide) (by omega) hsplit1.1 hbeta0C honeC hzeroB
  dsimp only at hloop2
  have hr1P := p3Fn1AccumEF3_props 26 f2 beta0 P3EF3.one ⟨0, 0, 0⟩ 0 hzeroB honeC
  have hr1Can := (hsplit1.2 beta0 P3EF3.one ⟨0, 0, 0⟩).1
  have hr1Sz0 := (hsplit1.2 beta0 P3EF3.one ⟨0, 0, 0⟩).2
  generalize hr1Eq : p3Fn1AccumEF3 26 f2 beta0 P3EF3.one ⟨0, 0, 0⟩ = r1 at hloop2 hr1P hr1Can hr1Sz0 hf4Eq
  have hr1Sz : r1.1.size = 1632 := by omega
  have hsplit2 := hcanSplit 20 48 r1.1 (by omega) hr1Can
  have hp2b : RunsTo 3
      { ops := p3FnOps_1, ip := 149, codeSep := cs,
        stack := encodeScriptNum 0 :: r1.1 :: pushP3EF3 beta0 (pushP3EF3 r1.2.1
                  (encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: pushP3EF3 r1.2.2 baseAfterCP)),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 152, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 20) :: r1.1 :: pushP3EF3 beta0 (pushP3EF3 r1.2.1
                  (pushP3EF3 ⟨0, 0, 0⟩ (pushP3EF3 r1.2.2 baseAfterCP))),
        altStack := alt, controlStack := .loop 151 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 29 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 30 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_20]
    exact runsTo_begin _ rfl hact (p3_fn1_lt 151 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 31 (by decide)))
  have hloop3 := p3_fn1_loop3 tx idx cfg hcfg fn htbl alt cs ctrl hact
    20 0 r1.1 beta0 r1.2.1 ⟨0, 0, 0⟩ (pushP3EF3 r1.2.2 baseAfterCP)
    (by decide) (by decide) (by omega) hsplit2.1 hbeta0C hr1P.1 hzeroB
  dsimp only at hloop3
  have hr2P := p3Fn1AccumEF3_props 20 r1.1 beta0 r1.2.1 ⟨0, 0, 0⟩ 0 hzeroB hr1P.1
  have hr2Can := (hsplit2.2 beta0 r1.2.1 ⟨0, 0, 0⟩).1
  have hr2Sz0 := (hsplit2.2 beta0 r1.2.1 ⟨0, 0, 0⟩).2
  generalize hr2Eq : p3Fn1AccumEF3 20 r1.1 beta0 r1.2.1 ⟨0, 0, 0⟩ = r2 at hloop3 hr2P hr2Can hr2Sz0 hf4Eq
  have hr2Sz : r2.1.size = 1152 := by omega
  have hsplit3 := hcanSplit 48 0 r2.1 (by omega) hr2Can
  have hp2c : RunsTo 3
      { ops := p3FnOps_1, ip := 157, codeSep := cs,
        stack := encodeScriptNum 0 :: r2.1 :: pushP3EF3 beta0 (pushP3EF3 r2.2.1
                  (pushP3EF3 r2.2.2 (pushP3EF3 r1.2.2 baseAfterCP))),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 160, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 48) :: r2.1 :: pushP3EF3 beta0 (pushP3EF3 r2.2.1
                  (encodeScriptNum r2.2.2.c2 :: encodeScriptNum r2.2.2.c1 :: encodeScriptNum r2.2.2.c0 ::
                   pushP3EF3 r1.2.2 baseAfterCP)),
        altStack := alt, controlStack := .loop 159 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 37 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c3 38 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_48]
    exact runsTo_begin _ rfl hact (p3_fn1_lt 159 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c3 39 (by decide)))
  have hloop4 := p3_fn1_loop4 tx idx cfg hcfg fn htbl alt cs ctrl hact
    48 26 r2.1 beta0 r2.2.1 r1.2.2
    (encodeScriptNum r2.2.2.c2) (encodeScriptNum r2.2.2.c1) (encodeScriptNum r2.2.2.c0) baseAfterCP
    (by decide) (by decide) (by omega) hsplit3.1 hbeta0C hr2P.1 hr1P.2
  dsimp only at hloop4
  have hr3P := p3Fn1AccumEF3_props 48 r2.1 beta0 r2.2.1 r1.2.2 26 hr1P.2 hr2P.1
  have hr3Sz0 := (hsplit3.2 beta0 r2.2.1 r1.2.2).2
  generalize hr3Eq : p3Fn1AccumEF3 48 r2.1 beta0 r2.2.1 r1.2.2 = r3 at hloop4 hr3P hr3Sz0 hf4Eq
  have hr3Empty : r3.1 = ByteArray.empty := p3_ba_eq_empty_of_size_zero (by change r3.1.size = 0; omega)
  let mid24 : List ByteArray := pushP3EF3 r2.2.2 (pushP3EF3 r3.2.2 (cpZG9 ++ cpZ9))
  have hmid24Len : mid24.length = 24 := by simp [mid24, cpZG9, cpZ9, pushP3EF3]
  have hmidAppEq : pushP3EF3 r2.2.2 (pushP3EF3 r3.2.2 baseAfterCP) = mid24 ++ qs17.map encodeScriptNum ++ tailBase := by
    simp only [mid24, baseAfterCP, s104, pushP3EF3, List.append_assoc, List.cons_append]
  have hp2d : RunsTo 21
      { ops := p3FnOps_1, ip := 165, codeSep := cs,
        stack := encodeScriptNum 0 :: r3.1 :: pushP3EF3 beta0 (pushP3EF3 r3.2.1
                  (encodeScriptNum r2.2.2.c2 :: encodeScriptNum r2.2.2.c1 :: encodeScriptNum r2.2.2.c0 ::
                   pushP3EF3 r3.2.2 baseAfterCP)),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 174, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 17) :: ByteArray.empty ::
                 (mid24 ++ qs17.reverse.reverse.map encodeScriptNum ++ tailBase),
        altStack := alt, controlStack := .loop 173 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [List.reverse_reverse]
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + ((1 + 12) + (1 + (1 + (1 + 0)))))))) = 21)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 5 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 6 (by decide)) (by decide) (by decide)
    apply rt_eqVerify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 7 (by decide)) hr3Empty
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 8 (by decide))
    apply rt_push (.direct 1) p3FnId_71 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn71 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 10 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_71) decode_p3FnBody_71
      ⟨hcfg, rfl, rfl, rfl, 5, encodeScriptNum r3.2.1.c0,
       encodeScriptNum beta0.c2, encodeScriptNum beta0.c1, encodeScriptNum beta0.c0,
       encodeScriptNum r3.2.1.c2, encodeScriptNum r3.2.1.c1,
       pushP3EF3 beta0 (pushP3EF3 r3.2.1 (mid24 ++ qs17.map encodeScriptNum ++ tailBase)),
       mid24 ++ qs17.map encodeScriptNum ++ tailBase,
       by decide, rfl, by rw [← hmidAppEq]; rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 11 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 12 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    exact runsTo_begin _ rfl hact (p3_fn1_lt 173 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c4 13 (by decide)))
  have hloop5 := p3_fn1_loop5 tx idx cfg hcfg fn alt cs ctrl hact
    qs17.reverse ByteArray.empty mid24 tailBase
    (by simp [hqsLen]) (by simp [hqsLen]) hmid24Len (by simp [hqsLen])
    (fun q hq => hqsB q (List.mem_reverse.mp hq))
  rw [show qs17.reverse.length = 17 from by simp [hqsLen]] at hloop5
  let qs51 := p3Fn1PackQ qs17.reverse ByteArray.empty
  have hqs51Sz : qs51.size ≤ 51 := by
    have hlen : ∀ (l : List Int) (b : ByteArray), (∀ q ∈ l, 0 ≤ q ∧ q < 8388608) →
        (p3Fn1PackQ l b).size = b.size + 3 * l.length := by
      intro l; induction l with
      | nil => intro b _; simp [p3Fn1PackQ]
      | cons q t ih =>
        intro b hq
        have hq0 := hq q (by simp)
        have hq0a := hq0.1; have hq0b := hq0.2
        have hp : padScriptNum (encodeScriptNum q) 3 = some (uLeBytes q 3) := by
          have hqn : q = Int.ofNat q.toNat := by rw [Int.ofNat_eq_natCast]; exact (Int.toNat_of_nonneg hq0a).symm
          rw [hqn]; unfold uLeBytes; exact p3rh_pad_some (p3rh_pad_u24 q.toNat (by omega))
        have hu3 := p3rh_pad_size hp
        dsimp only [p3Fn1PackQ]
        rw [ih _ (fun x hx => hq x (List.mem_cons_of_mem q hx))]
        have hadd : (b ++ uLeBytes q 3).size = b.size + 3 := by
          change (b ++ uLeBytes q 3).data.size = b.data.size + 3
          rw [ba_data_append, Array.size_append]; change b.size + (uLeBytes q 3).size = b.size + 3; omega
        simp only [List.length_cons]; omega
    have h := hlen qs17.reverse ByteArray.empty (fun q hq => hqsB q (List.mem_reverse.mp hq))
    have h0 : ByteArray.empty.size = 0 := rfl
    rw [h0] at h; simp only [List.length_reverse, hqsLen] at h
    change qs51.size = 0 + 3 * 17 at h; omega
  let fp30 : List Int :=
    [beta0.c0, beta0.c1, beta0.c2, beta1.c0, beta1.c1, beta1.c2,
     cpZ.trace, cpZ.minorSum, cpZ.norm, fpSub zeta.c0 cpZ.trace, zeta.c1, zeta.c2,
     cpZ.adj.c0, cpZ.adj.c1, cpZ.adj.c2,
     cpZG.trace, cpZG.minorSum, cpZG.norm, fpSub zg.c0 cpZG.trace, zg.c1, zg.c2,
     cpZG.adj.c0, cpZG.adj.c1, cpZG.adj.c2,
     r3.2.2.c0, r3.2.2.c1, r3.2.2.c2, r2.2.2.c0, r2.2.2.c1, r2.2.2.c2]
  let rem12 : List ByteArray := pushP3EF3 zeta (pushP3EF3 alpha [v3, v2, v1, v0, f2, f4])
  have hmidTailEq : mid24 ++ tailBase = fp30.reverse.map encodeScriptNum ++ rem12 := rfl
  have hp2e : RunsTo 3
      { ops := p3FnOps_1, ip := 188, codeSep := cs,
        stack := encodeScriptNum 0 :: qs51 :: (mid24 ++ tailBase),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 191, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 30) :: qs51 :: (fp30.reverse.map encodeScriptNum ++ rem12),
        altStack := alt, controlStack := .loop 190 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hmidTailEq]
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 28 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c4 29 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_30]
    exact runsTo_begin _ rfl hact (p3_fn1_lt 190 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c4 30 (by decide)))
  have hfp30B : ∀ x ∈ fp30, 0 ≤ x ∧ FitsNum x := by
    have hfp : ∀ {x : Int}, FpCanon x → 0 ≤ x ∧ FitsNum x := fun h => ⟨h.1, p3rh_fits_fp h⟩
    have hcons : ∀ {a : Int} {l : List Int}, (0 ≤ a ∧ FitsNum a) → (∀ y ∈ l, 0 ≤ y ∧ FitsNum y) →
        ∀ y ∈ a :: l, 0 ≤ y ∧ FitsNum y := fun ha hl y hy => by
      cases hy with | head => exact ha | tail _ h => exact hl y h
    apply hcons (hfp hbeta0C.1); apply hcons (hfp hbeta0C.2.1); apply hcons (hfp hbeta0C.2.2)
    apply hcons (hfp hbeta1C.1); apply hcons (hfp hbeta1C.2.1); apply hcons (hfp hbeta1C.2.2)
    apply hcons (hfp hcpZ.1); apply hcons (hfp hcpZ.2.1); apply hcons (hfp hcpZ.2.2.1)
    apply hcons (hfp hcpZ.2.2.2.1); apply hcons (hfp hcpZ.2.2.2.2.1); apply hcons (hfp hcpZ.2.2.2.2.2.1)
    apply hcons (hfp hcpZ.2.2.2.2.2.2.1); apply hcons (hfp hcpZ.2.2.2.2.2.2.2.1); apply hcons (hfp hcpZ.2.2.2.2.2.2.2.2)
    apply hcons (hfp hcpZG.1); apply hcons (hfp hcpZG.2.1); apply hcons (hfp hcpZG.2.2.1)
    apply hcons (hfp hcpZG.2.2.2.1); apply hcons (hfp hcpZG.2.2.2.2.1); apply hcons (hfp hcpZG.2.2.2.2.2.1)
    apply hcons (hfp hcpZG.2.2.2.2.2.2.1); apply hcons (hfp hcpZG.2.2.2.2.2.2.2.1); apply hcons (hfp hcpZG.2.2.2.2.2.2.2.2)
    apply hcons ⟨hr3P.2.1, p3rh_fits_mulP (by decide) hr3P.2.1 hr3P.2.2.1⟩
    apply hcons ⟨hr3P.2.2.2.1, p3rh_fits_mulP (by decide) hr3P.2.2.2.1 hr3P.2.2.2.2.1⟩
    apply hcons ⟨hr3P.2.2.2.2.2.1, p3rh_fits_mulP (by decide) hr3P.2.2.2.2.2.1 hr3P.2.2.2.2.2.2⟩
    apply hcons ⟨hr2P.2.1, p3rh_fits_mulP (by decide) hr2P.2.1 hr2P.2.2.1⟩
    apply hcons ⟨hr2P.2.2.2.1, p3rh_fits_mulP (by decide) hr2P.2.2.2.1 hr2P.2.2.2.2.1⟩
    apply hcons ⟨hr2P.2.2.2.2.2.1, p3rh_fits_mulP (by decide) hr2P.2.2.2.2.2.1 hr2P.2.2.2.2.2.2⟩
    intro _ h; cases h
  have hfp30Len : fp30.length = 30 := rfl
  have hloop6 := p3_fn1_loop6 tx idx cfg hcfg fn alt cs ctrl hact fp30 qs51 rem12
    (by rw [hfp30Len]; decide) (by rw [hfp30Len]; decide) (by rw [hfp30Len]; omega) hfp30B
  rw [hfp30Len] at hloop6
  have hp2f : RunsTo 4
      { ops := p3FnOps_1, ip := 209, codeSep := cs,
        stack := encodeScriptNum 0 :: p3Fn1PackFp fp30 qs51 :: rem12,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 213, codeSep := cs,
        stack := pushP3EF3 zeta (pushP3EF3 alpha [v3, v2, v1, v0, f2]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 9 (by decide))
    apply rt_smallInt 12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 10 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 11 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_eqVerify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 12 (by decide)) hf4Eq
    exact runsTo_refl _
  have hA := runsTo_trans hp2a (runsTo_trans hloop2 (runsTo_trans hp2b (runsTo_trans hloop3 (runsTo_trans hp2c hloop4))))
  have hB := runsTo_trans hp2d (runsTo_trans hloop5 (runsTo_trans hp2e (runsTo_trans hloop6 hp2f)))
  apply rt_cast_cost (by omega :
    (928 + (6370 + (3 + (4700 + (3 + 11760))))) +
    (21 + (238 + (3 + (540 + 4)))) = 24570)
  exact runsTo_trans hA hB

/-- Pure mathematical 42-element `P3EF3` list fed into `fn[1]`'s 5 AIR DAG chunks at `ip=349`. -/
def p3Fn1InitEf42 (zeta alpha : P3EF3) (f2 : ByteArray) : List P3EF3 :=
  let z32 := P3EF3.pow2k zeta 5
  let z1024 := P3EF3.pow2k z32 5
  let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
  let z_m1 : P3EF3 := ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩
  let z_mGH : P3EF3 := ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩
  let pm1gh := P3EF3.mul z_m1 z_mGH
  let p1024gh := P3EF3.mul z1024_m1 z_mGH
  let p1024m1 := P3EF3.mul z1024_m1 z_m1
  let pm1gh2 := P3EF3.mul pm1gh z_mGH
  let prod5 := (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale z32 p3Fn1ScaleInv)).1
  let baseEf8 : List P3EF3 := [prod5, pm1gh2, p1024m1, p1024gh, pm1gh, z1024_m1, z1024, alpha]
  let ef25 := p3UnpackEF3List ((f2.extract 144 f2.size).extract 0 408) 17 baseEf8
  p3UnpackEF3List ((f2.extract 624 f2.size).extract 0 408) 17 ef25

private theorem p3Fn1BlocksCanon_to_p3BlocksCanon : ∀ n bs, p3Fn1BlocksCanon n bs → p3BlocksCanon n bs
  | 0, _, _ => trivial
  | k + 1, _, ⟨h0, hr⟩ => ⟨h0, p3Fn1BlocksCanon_to_p3BlocksCanon k _ hr⟩

private theorem p3Fn1Loop7_canon : ∀ n (m c : P3EF3), m.canonical → (p3Fn1Loop7 n m c).1.canonical
  | 0, _, _, hm => hm
  | k + 1, _, _, _ => p3Fn1Loop7_canon k _ _ (p3ef3_mul_canon _ _)

private theorem p3Fn1InitEf42_props (zeta alpha : P3EF3) (f2 : ByteArray)
    (hzeta : zeta.canonical) (halpha : alpha.canonical) (hf2Sz : f2.size = 2256)
    (hf2Can : p3Fn1BlocksCanon 94 f2) :
    (p3Fn1InitEf42 zeta alpha f2).length = 42 ∧
    (∀ e ∈ p3Fn1InitEf42 zeta alpha f2, e.canonical) := by
  have hbc : p3BlocksCanon 94 f2 := p3Fn1BlocksCanon_to_p3BlocksCanon 94 f2 hf2Can
  have hbc1 : p3BlocksCanon 17 ((f2.extract 144 f2.size).extract 0 408) := by
    have hdrop := p3BlocksCanon_drop f2 6 88 (by omega) hbc
    have hpre : p3BlocksCanon 17 (f2.extract (24 * 6) f2.size) := by
      have hsub : ∀ a b bs, p3BlocksCanon (a + b) bs → p3BlocksCanon a bs := by
        intro a; induction a with
        | zero => intro _ _ _; trivial
        | succ a' ih => intro b bs h; rw [show a' + 1 + b = (a' + b) + 1 from by omega] at h; exact ⟨h.1, ih b _ h.2⟩
      exact hsub 17 71 _ hdrop
    exact p3BlocksCanon_prefix (f2.extract 144 f2.size) 17 408 (by decide)
      (by rw [ba_size_extract f2 144 f2.size (by omega)]; omega) hpre
  have hbc2 : p3BlocksCanon 17 ((f2.extract 624 f2.size).extract 0 408) := by
    have hdrop := p3BlocksCanon_drop f2 26 68 (by omega) hbc
    have hpre : p3BlocksCanon 17 (f2.extract (24 * 26) f2.size) := by
      have hsub : ∀ a b bs, p3BlocksCanon (a + b) bs → p3BlocksCanon a bs := by
        intro a; induction a with
        | zero => intro _ _ _; trivial
        | succ a' ih => intro b bs h; rw [show a' + 1 + b = (a' + b) + 1 from by omega] at h; exact ⟨h.1, ih b _ h.2⟩
      exact hsub 17 51 _ hdrop
    exact p3BlocksCanon_prefix (f2.extract 624 f2.size) 17 408 (by decide)
      (by rw [ba_size_extract f2 624 f2.size (by omega)]; omega) hpre
  unfold p3Fn1InitEf42
  dsimp only
  refine ⟨by rw [p3UnpackEF3List_length, p3UnpackEF3List_length]; rfl, ?_⟩
  have hbaseCan : ∀ e ∈ [(p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale (P3EF3.pow2k zeta 5) p3Fn1ScaleInv)).1,
      P3EF3.mul (P3EF3.mul ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩ ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩)
        ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩,
      P3EF3.mul ⟨fpSub (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c0 1, (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c1, (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c2⟩
        ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩,
      P3EF3.mul ⟨fpSub (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c0 1, (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c1, (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c2⟩
        ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩,
      P3EF3.mul ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩ ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩,
      ⟨fpSub (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c0 1, (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c1, (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).c2⟩,
      P3EF3.pow2k (P3EF3.pow2k zeta 5) 5, alpha], e.canonical := by
    have hz1024C : (P3EF3.pow2k (P3EF3.pow2k zeta 5) 5).canonical :=
      p3rh_ef3_pow2k_canon _ 5 (p3rh_ef3_pow2k_canon zeta 5 hzeta)
    have hinv32C : (⟨p3Inv32, 0, 0⟩ : P3EF3).canonical :=
      ⟨p3rh_consts_canon.2.2.2.2.2, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn1Loop7_canon 5 _ _ hinv32C
    · exact p3ef3_mul_canon _ _
    · exact p3ef3_mul_canon _ _
    · exact p3ef3_mul_canon _ _
    · exact p3ef3_mul_canon _ _
    · exact ⟨p3rh_fpSub_canon _ _, hz1024C.2.1, hz1024C.2.2⟩
    · exact hz1024C
    · exact halpha
  exact p3UnpackEF3List_canon _ 17 _ hbc2 (p3UnpackEF3List_canon _ 17 _ hbc1 hbaseCan)

/-- Exact 131-item input stack passed into the 5 AIR DAG chunks at `ip=349`. -/
def p3Fn1DagInput (zeta alpha : P3EF3) (v3 v2 v1 v0 f2 : ByteArray) : List ByteArray :=
  let z32 := P3EF3.pow2k zeta 5
  let z1024 := P3EF3.pow2k z32 5
  let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
  let z_m1 : P3EF3 := ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩
  let z_mGH : P3EF3 := ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩
  let pm1gh := P3EF3.mul z_m1 z_mGH
  let p1024gh := P3EF3.mul z1024_m1 z_mGH
  let p1024m1 := P3EF3.mul z1024_m1 z_m1
  let pm1gh2 := P3EF3.mul pm1gh z_mGH
  let prod5 := (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale z32 p3Fn1ScaleInv)).1
  let base29 :=
    pushP3EF3 prod5 (pushP3EF3 pm1gh2 (pushP3EF3 p1024m1 (pushP3EF3 p1024gh
      (pushP3EF3 pm1gh (pushP3EF3 z1024_m1 (pushP3EF3 z1024 (pushP3EF3 alpha [v3, v2, v1, v0, f2])))))))
  let u51_a := p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 base29
  p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 u51_a

private theorem p3Fn1DagInput_eq_push (zeta alpha : P3EF3) (v3 v2 v1 v0 f2 : ByteArray)
    (hf2Sz : f2.size = 2256) :
    p3Fn1DagInput zeta alpha v3 v2 v1 v0 f2 =
      pushP3EF3List (p3Fn1InitEf42 zeta alpha f2) [v3, v2, v1, v0, f2] := by
  have hop1Sz : ((f2.extract 144 f2.size).extract 0 408).size = 408 := by
    have h1 : (f2.extract 144 f2.size).size = 2112 := by rw [ba_size_extract f2 144 f2.size (by omega)]; omega
    rw [ba_size_extract _ 0 408 (by decide)]; omega
  have hop2Sz : ((f2.extract 624 f2.size).extract 0 408).size = 408 := by
    have h1 : (f2.extract 624 f2.size).size = 1632 := by rw [ba_size_extract f2 624 f2.size (by omega)]; omega
    rw [ba_size_extract _ 0 408 (by decide)]; omega
  let z32 := P3EF3.pow2k zeta 5
  let z1024 := P3EF3.pow2k z32 5
  let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
  let z_m1 : P3EF3 := ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩
  let z_mGH : P3EF3 := ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩
  let pm1gh := P3EF3.mul z_m1 z_mGH
  let p1024gh := P3EF3.mul z1024_m1 z_mGH
  let p1024m1 := P3EF3.mul z1024_m1 z_m1
  let pm1gh2 := P3EF3.mul pm1gh z_mGH
  let prod5 := (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale z32 p3Fn1ScaleInv)).1
  let baseEf8 : List P3EF3 := [prod5, pm1gh2, p1024m1, p1024gh, pm1gh, z1024_m1, z1024, alpha]
  have h1 := p3UnpackU64Push_eq_ef3List ((f2.extract 144 f2.size).extract 0 408) 17 baseEf8 [v3, v2, v1, v0, f2] (by omega)
  have h2 := p3UnpackU64Push_eq_ef3List ((f2.extract 624 f2.size).extract 0 408) 17
    (p3UnpackEF3List ((f2.extract 144 f2.size).extract 0 408) 17 baseEf8) [v3, v2, v1, v0, f2] (by omega)
  have h51 : 3 * 17 = 51 := rfl
  rw [h51] at h1 h2
  exact (congrArg (fun s => p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 s) h1).trans h2

/-- Phase 3 (`ip=213..392`): Lagrange/vanishing basis, non-zero checks `z1024 ≠ ±1`, `loop7`,
    2×51 witness unpacks, all 5 concretely certified AIR DAG chunks (`p3Fn1DagCost = 10135`),
    and `loop8..9` cleanup leaving `air1 = p3Fn1Air1Eval ...` on top. -/
private theorem p3_fn1_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (zeta alpha : P3EF3) (u0 u1 u2 u3 : Int) (f2 : ByteArray)
    (hzetaC : zeta.canonical) (halphaC : alpha.canonical) (hf2Sz : f2.size = 2256)
    (hf2Can : p3Fn1BlocksCanon 94 f2)
    (hu0 : 0 ≤ u0 ∧ u0 < (2 ^ 64 : Int)) (hu1 : 0 ≤ u1 ∧ u1 < (2 ^ 64 : Int))
    (hu2 : 0 ≤ u2 ∧ u2 < (2 ^ 64 : Int)) (hu3 : 0 ≤ u3 ∧ u3 < (2 ^ 64 : Int))
    (hne1 :
      let z1024 := P3EF3.pow2k (P3EF3.pow2k zeta 5) 5
      ((fpSub z1024.c0 1 != 0) || (z1024.c1 != 0) || (z1024.c2 != 0)) = true)
    (hnem1 :
      let z1024 := P3EF3.pow2k (P3EF3.pow2k zeta 5) 5
      (((z1024.c0 + 1) % P != 0) || (z1024.c1 != 0) || (z1024.c2 != 0)) = true) :
    let z32 := P3EF3.pow2k zeta 5
    let z1024 := P3EF3.pow2k z32 5
    let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
    let z_m1 : P3EF3 := ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩
    let z_mGH : P3EF3 := ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩
    let pm1gh := P3EF3.mul z_m1 z_mGH
    let p1024gh := P3EF3.mul z1024_m1 z_mGH
    let v0 := encodeScriptNum u0
    let v1 := encodeScriptNum u1
    let v2 := encodeScriptNum u2
    let v3 := encodeScriptNum u3
    let air1 := p3Fn1Air1Eval u0 u1 u2 u3 (p3Fn1InitEf42 zeta alpha f2)
    air1.canonical ∧
    RunsTo (3849 + p3Fn1DagCost)
      { ops := p3FnOps_1, ip := 213, codeSep := cs,
        stack := pushP3EF3 zeta (pushP3EF3 alpha [v3, v2, v1, v0, f2]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 392, codeSep := cs,
        stack := pushP3EF3 air1 (pushP3EF3 p1024gh (pushP3EF3 pm1gh
                  (pushP3EF3 z1024_m1 (pushP3EF3 z1024 (pushP3EF3 alpha [v3, v2, v1, v0, f2]))))),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let v0 := encodeScriptNum u0
  let v1 := encodeScriptNum u1
  let v2 := encodeScriptNum u2
  let v3 := encodeScriptNum u3
  let rest8 : List ByteArray := pushP3EF3 alpha [v3, v2, v1, v0, f2]
  let z32 := P3EF3.pow2k zeta 5
  let z1024 := P3EF3.pow2k z32 5
  have hz32C : z32.canonical := p3rh_ef3_pow2k_canon zeta 5 hzetaC
  have hz1024C : z1024.canonical := p3rh_ef3_pow2k_canon z32 5 hz32C
  let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
  let z_m1 : P3EF3 := ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩
  let z_mGH : P3EF3 := ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩
  have hz1024m1C : z1024_m1.canonical := ⟨p3rh_fpSub_canon _ _, hz1024C.2.1, hz1024C.2.2⟩
  have hzm1C : z_m1.canonical := ⟨p3rh_fpSub_canon _ _, hzetaC.2.1, hzetaC.2.2⟩
  have hzmGHC : z_mGH.canonical := ⟨p3rh_fpSub_canon _ _, hzetaC.2.1, hzetaC.2.2⟩
  let pm1gh := P3EF3.mul z_m1 z_mGH
  let p1024gh := P3EF3.mul z1024_m1 z_mGH
  let p1024m1 := P3EF3.mul z1024_m1 z_m1
  let pm1gh2 := P3EF3.mul pm1gh z_mGH
  have hpm1ghC : pm1gh.canonical := p3ef3_mul_canon _ _
  have hsc32 := p3rh_scale_pre hz32C p3rh_consts_canon.2.1
  have hsubPre : ∀ {x y : Int}, FpCanon x → FpCanon y →
      FitsNum x ∧ FitsNum y ∧ FitsNum (x - y) ∧ FitsNum (x - y + P) ∧ 0 ≤ x - y + P := by
    intro x y hx hy
    have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
    have hP : P < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
    have h2P : 2 * P < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
    exact ⟨p3rh_fits_fp hx, p3rh_fits_fp hy,
           fitsNum_of_natAbs_lt (x - y) 9 (by decide) (by omega),
           fitsNum_of_nonneg_lt (by omega) (by omega : x - y + P < (256 ^ 9 : Int)) (by decide), by omega⟩
  have honeFp : FpCanon 1 := ⟨by decide, by unfold P pGoldilocks; decide⟩
  have hghFp : FpCanon p3ShiftGH := ⟨by decide, by unfold P pGoldilocks p3ShiftGH; decide⟩
  have hsub1_1024 := hsubPre hz1024C.1 honeFp
  have hsub1_z := hsubPre hzetaC.1 honeFp
  have hsubGH_z := hsubPre hzetaC.1 hghFp
  have hEncBool : ∀ b : Bool, encodeBool b = encodeScriptNum (if b then 1 else 0) := by
    intro b; cases b
    · rfl
    · exact (encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hFitsBool : ∀ b : Bool, FitsNum (if b then (1 : Int) else 0) := by
    intro b; cases b <;> exact fitsNum_small _ (by decide)
  have hboolOrAssoc : ∀ (a b c : Int),
      toBool (encodeBool (((if (a != 0 || b != 0) then (1 : Int) else 0) != 0) || (c != 0))) =
      ((a != 0) || (b != 0) || (c != 0)) := by
    intro a b c; cases (a != 0) <;> cases (b != 0) <;> cases (c != 0) <;> decide
  have hz1024p1C : FpCanon ((z1024.c0 + 1) % P) :=
    ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
  have hinv32C : (⟨p3Inv32, 0, 0⟩ : P3EF3).canonical :=
    ⟨p3rh_consts_canon.2.2.2.2.2, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
  have hsc32C : (P3EF3.scale z32 p3Fn1ScaleInv).canonical := p3rh_ef3_scale_canon z32 p3Fn1ScaleInv
  let midStack : List ByteArray :=
    pushP3EF3 pm1gh2 (pushP3EF3 p1024m1 (pushP3EF3 p1024gh (pushP3EF3 pm1gh
      (pushP3EF3 z1024_m1 (pushP3EF3 z1024 (pushP3EF3 z32 rest8))))))
  have hp3a : RunsTo 1242
      { ops := p3FnOps_1, ip := 213, codeSep := cs, stack := pushP3EF3 zeta rest8,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 324, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 5) :: pushP3EF3 ⟨p3Inv32, 0, 0⟩
                  (pushP3EF3 (P3EF3.scale z32 p3Fn1ScaleInv) midStack),
        altStack := alt, controlStack := .loop 323 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + ((1 + 6) + (1 + (1 + ((1 + (2 + 81 * 5)) + (1 + ((1 + 6) + (1 + (1 + ((1 + (2 + 81 * 5)) + (1 + (1 + (1 + (1 + ((1 + 5) + (1 + ((1 + 6) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 5) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 5) + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 1) + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 1242)
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 13 (by decide))
    rw [p3rh_enc_4]
    apply rt_invoke cert_p3_fn97 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 14 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 15 (by decide))
    apply rt_push (.direct 1) p3FnId_79 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn79 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 17 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_79) decode_p3FnBody_79
      ⟨hcfg, htbl, rfl, rfl, 5, zeta, _, by decide, by decide, hzetaC, rfl, rfl, rfl⟩
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 18 (by decide))
    rw [p3rh_enc_4]
    apply rt_invoke cert_p3_fn97 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 19 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 20 (by decide))
    apply rt_push (.direct 1) p3FnId_79 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn79 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 22 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_79) decode_p3FnBody_79
      ⟨hcfg, htbl, rfl, rfl, 5, z32, _, by decide, by decide, hz32C, rfl, rfl, rfl⟩
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 23 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 24 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 25 (by decide))
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 26 (by decide))
    rw [p3rh_enc_3]
    apply rt_invoke cert_p3_fn41 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 27 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
      ⟨hcfg, rfl, rfl, rfl, z1024.c0, 1, _, hsub1_1024.1, hsub1_1024.2.1, hsub1_1024.2.2.1, hsub1_1024.2.2.2.1, hsub1_1024.2.2.2.2, rfl, rfl⟩
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 28 (by decide))
    rw [p3rh_enc_4]
    apply rt_invoke cert_p3_fn97 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 29 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 30 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 31 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_boolOr hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 32 (by decide)) (p3rh_fits_fp hz1024m1C.1) (p3rh_fits_fp hz1024C.2.1)
    rw [hEncBool]
    apply rt_over hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 33 (by decide))
    apply rt_boolOr hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 34 (by decide)) (hFitsBool _) (p3rh_fits_fp hz1024C.2.2)
    apply rt_verify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 35 (by decide))
      (by rw [hboolOrAssoc]; exact hne1)
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 36 (by decide))
    apply rt_push (.direct 1) p3FnId_64 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 37 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn64 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 38 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_64) decode_p3FnBody_64
      ⟨hcfg, rfl, rfl, rfl, 5, z1024.c0, _, by decide, rfl, p3rh_fits_fp hz1024C.1,
       fitsNum_of_nonneg_lt (by have := hz1024C.1.1; omega)
         (by have := hz1024C.1.2; have hP : P + 1 < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
             omega : z1024.c0 + 1 < (256 ^ 9 : Int)) (by decide),
       by have := hz1024C.1.1; omega, rfl, rfl⟩
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c5 39 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 0 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_boolOr hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 1 (by decide)) (p3rh_fits_fp hz1024p1C) (p3rh_fits_fp hz1024C.2.1)
    rw [hEncBool]
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 2 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 3 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_boolOr hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 4 (by decide)) (hFitsBool _) (p3rh_fits_fp hz1024C.2.2)
    apply rt_verify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 5 (by decide))
      (by rw [hboolOrAssoc]; exact hnem1)
    apply rt_smallInt 11 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 6 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 7 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 8 (by decide))
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 9 (by decide))
    rw [p3rh_enc_3]
    apply rt_invoke cert_p3_fn41 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 10 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
      ⟨hcfg, rfl, rfl, rfl, zeta.c0, 1, _, hsub1_z.1, hsub1_z.2.1, hsub1_z.2.2.1, hsub1_z.2.2.2.1, hsub1_z.2.2.2.2, rfl, rfl⟩
    apply rt_smallInt 12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 11 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 12 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) p3FnId_73 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn73 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 14 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_73) decode_p3FnBody_73
      ⟨hcfg, htbl, rfl, rfl, rfl, zeta.c0, _, _, hsubGH_z.1, hsubGH_z.2.2.1, hsubGH_z.2.2.2.1, hsubGH_z.2.2.2.2, rfl, rfl⟩
    apply rt_smallInt 13 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 15 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 16 (by decide)) (fitsNum_small 13 (by decide)) rfl
    apply rt_smallInt 13 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 17 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 18 (by decide)) (fitsNum_small 13 (by decide)) rfl
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 19 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 20 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 16 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 21 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 22 (by decide)) (fitsNum_small 16 (by decide)) rfl
    apply rt_smallInt 16 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 23 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 24 (by decide)) (fitsNum_small 16 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 25 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 26 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, z_m1, z_mGH, _, hzm1C, hzmGHC, rfl, rfl⟩
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 27 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 28 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 29 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 30 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 31 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 32 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_smallInt 6 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 33 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 34 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 35 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_19]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 36 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 37 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_19]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 38 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c6 39 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 0 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, z1024_m1, z_mGH, _, hz1024m1C, hzmGHC, rfl, rfl⟩
    apply rt_smallInt 10 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 1 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 2 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_smallInt 10 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 3 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 4 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_smallInt 10 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 5 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 6 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_smallInt 10 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 7 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 8 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 9 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_21]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 10 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 11 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_21]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 12 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 13 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 14 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, z1024_m1, z_m1, _, hz1024m1C, hzm1C, rfl, rfl⟩
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 15 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 16 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 17 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 18 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 19 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 20 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 21 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 22 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 23 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_23]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 24 (by decide)) (fitsNum_small 23 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 25 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_23]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 26 (by decide)) (fitsNum_small 23 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 27 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 28 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, pm1gh, z_mGH, _, hpm1ghC, hzmGHC, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 29 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_20]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 30 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 31 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_20]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 32 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 33 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_20]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 34 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_push (.direct 6) _ hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 35 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_scaleInv]
    apply rt_smallInt 9 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 36 (by decide))
    rw [p3rh_enc_9]
    apply rt_invoke cert_p3_fn101 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 37 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
      ⟨hcfg, htbl, rfl, rfl, rfl, z32, p3Fn1ScaleInv, midStack,
       hsc32.1, hsc32.2.1, hsc32.2.2.1, hsc32.2.2.2.1, hsc32.2.2.2.2.1, hsc32.2.2.2.2.2.1,
       hsc32.2.2.2.2.2.2.1, hsc32.2.2.2.2.2.2.2.1, hsc32.2.2.2.2.2.2.2.2.1, hsc32.2.2.2.2.2.2.2.2.2, rfl, rfl⟩
    apply rt_push (.direct 1) p3FnId_82 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 38 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn82 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c7 39 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_82) decode_p3FnBody_82
      ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 0 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 1 (by decide)) (by decide) (by decide)
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 2 (by decide))
    exact runsTo_begin _ rfl hact (p3_fn1_lt 323 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c8 3 (by decide)))
  have hloop7 := p3_fn1_loop7 tx idx cfg hcfg fn htbl alt cs ctrl hact
    5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale z32 p3Fn1ScaleInv) midStack (by decide) (by decide) hinv32C hsc32C
  dsimp only at hloop7
  let l7 := p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale z32 p3Fn1ScaleInv)
  let base29 :=
    pushP3EF3 l7.1 (pushP3EF3 pm1gh2 (pushP3EF3 p1024m1 (pushP3EF3 p1024gh
      (pushP3EF3 pm1gh (pushP3EF3 z1024_m1 (pushP3EF3 z1024 rest8))))))
  let u51_a := p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 base29
  let dagIn := p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 u51_a
  have hu51Split : ∀ bs r, p3UnpackU64Push bs 51 r = p3UnpackU64Push bs 51 [] ++ r ∧
      (p3UnpackU64Push bs 51 []).length = 51 := by
    have h1 : ∀ n y r1 r2, p3UnpackU64Push y n (r1 ++ r2) = p3UnpackU64Push y n r1 ++ r2 := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ m ihm => intro y r1 r2; exact ihm (y.extract 8 y.size) (_ :: r1) r2
    have hlen : ∀ n y r1, (p3UnpackU64Push y n r1).length = n + r1.length := by
      intro n; induction n with
      | zero => intro _ _; simp [p3UnpackU64Push]
      | succ m ihm =>
        intro y r1
        rw [p3rh_unpack_step, ihm, List.length_cons]; omega
    intro bs r
    exact ⟨by simpa using h1 51 bs [] r, by rw [hlen]; rfl⟩
  have hp79 : u51_a[79]? = some f2 := by
    have hs := hu51Split ((f2.extract 144 f2.size).extract 0 408) base29
    change (p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 base29)[79]? = some f2
    rw [hs.1]
    have h := p3rh_get_app_right (p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 []) base29 28 f2 rfl
    rw [show (p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 []).length + 28 = 79 from by omega] at h
    exact h
  have hp3b : RunsTo 1069
      { ops := p3FnOps_1, ip := 329, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 l7.1 (pushP3EF3 l7.2 midStack),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 349, codeSep := cs, stack := dagIn,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + ((1 + 519) + (1 + (1 + (1 + (1 + ((1 + 519) + 0))))))))))))))))))) = 1069)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 9 (by decide))
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 10 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 11 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 12 (by decide))
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 13 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 14 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 15 (by decide))
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 16 (by decide))
    apply rt_push (.direct 1) p3FnId_65 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn65 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 18 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_65) decode_p3FnBody_65
      ⟨hcfg, rfl, rfl, rfl, 3, _, _, _, _, _,
       pushP3EF3 l7.1 (pushP3EF3 pm1gh2 (pushP3EF3 p1024m1 (pushP3EF3 p1024gh
         (pushP3EF3 pm1gh (pushP3EF3 z1024_m1 (pushP3EF3 z1024 [])))))), rest8,
       by decide, rfl, rfl, rfl, rfl⟩
    change RunsTo _
      { ops := p3FnOps_1, ip := 339, codeSep := cs, stack := base29,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 19 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_28]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 20 (by decide)) (fitsNum_small 28 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 21 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_144]
    apply rt_push (.direct 1) p3FnId_84 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 22 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn84 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 23 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_84) decode_p3FnBody_84
      ⟨hcfg, htbl, rfl, rfl, rfl, 144, f2, base29, by decide, by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x4f]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 24 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_79]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 25 (by decide)) (fitsNum_small 79 (by decide)) (item := f2) hp79
    apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 26 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_624]
    apply rt_push (.direct 1) p3FnId_84 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn84 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 28 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_84) decode_p3FnBody_84
      ⟨hcfg, htbl, rfl, rfl, rfl, 624, f2, u51_a, by decide, by omega, rfl, rfl⟩
    exact runsTo_refl _
  have hInit42 := p3Fn1InitEf42_props zeta alpha f2 hzetaC halphaC hf2Sz hf2Can
  have hdagCert := p3Fn1Dag_certified_run tx idx cfg hcfg fn htbl alt u0 u1 u2 u3 f2 (p3Fn1InitEf42 zeta alpha f2)
    hu0 hu1 hu2 hu3 hInit42.1 hInit42.2
  dsimp only at hdagCert
  rcases hdagCert with ⟨temps6, s1, s2, s3, s4, hair1Can, htemps6Len, hcDagEq, hd0, hd1, hd2, hd3, hd4⟩
  have hdagEqPush : dagIn = pushP3EF3List (p3Fn1InitEf42 zeta alpha f2) [v3, v2, v1, v0, f2] :=
    p3Fn1DagInput_eq_push zeta alpha v3 v2 v1 v0 f2 hf2Sz
  rw [← hdagEqPush] at hd0 hd4
  let air1 := p3Fn1Air1Eval u0 u1 u2 u3 (p3Fn1InitEf42 zeta alpha f2)
  have hdagRun : RunsTo (25 + p3Fn1DagCost)
      { ops := p3FnOps_1, ip := 349, codeSep := cs, stack := dagIn,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 364, codeSep := cs, stack := pushP3EF3 air1 (temps6 ++ dagIn),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega :
      1 + (1 + ((1 + (2 + 2319)) + (1 + (1 + ((1 + (2 + 2432)) + (1 + (1 + ((1 + (2 + 2162)) +
      (1 + (1 + ((1 + (2 + 1784)) + (1 + (1 + ((1 + (2 + 1438)) + 0)))))))))))))) = 25 + p3Fn1DagCost)
    apply rt_push (.direct 75) p3Fn1Dag0 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 29 (by decide)) (by decide) (by decide)
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 30 (by decide))
    rw [p3rh_enc_2]
    apply rt_invoke cert_p3_fn88 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 31 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88
      ⟨hcfg, rfl, rfl, p3Fn1Dag0, dagIn, s1, 2319, hd0, rfl, rfl, rfl⟩
    apply rt_push (.direct 75) p3Fn1Dag1 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 32 (by decide)) (by decide) (by decide)
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 33 (by decide))
    rw [p3rh_enc_2]
    apply rt_invoke cert_p3_fn88 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c8 34 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88
      ⟨hcfg, rfl, rfl, p3Fn1Dag1, s1, s2, 2432, hd1, rfl, rfl, rfl⟩
    apply rt_push (.direct 74) p3Fn1Dag2 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 0 (by decide)) (by decide) (by decide)
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 1 (by decide))
    rw [p3rh_enc_2]
    apply rt_invoke cert_p3_fn88 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 2 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88
      ⟨hcfg, rfl, rfl, p3Fn1Dag2, s2, s3, 2162, hd2, rfl, rfl, rfl⟩
    apply rt_push (.direct 75) p3Fn1Dag3 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 3 (by decide)) (by decide) (by decide)
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 4 (by decide))
    rw [p3rh_enc_2]
    apply rt_invoke cert_p3_fn88 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 5 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88
      ⟨hcfg, rfl, rfl, p3Fn1Dag3, s3, s4, 1784, hd3, rfl, rfl, rfl⟩
    apply rt_push (.direct 51) p3Fn1Dag4 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 6 (by decide)) (by decide) (by decide)
    apply rt_smallInt 2 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 7 (by decide))
    rw [p3rh_enc_2]
    apply rt_invoke cert_p3_fn88 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 8 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88
      ⟨hcfg, rfl, rfl, p3Fn1Dag4, s4, pushP3EF3 air1 (temps6 ++ dagIn), 1438, hd4, rfl, rfl, rfl⟩
    exact runsTo_refl _
  let altAir := encodeScriptNum air1.c0 :: encodeScriptNum air1.c1 :: encodeScriptNum air1.c2 :: alt
  have hp3c : RunsTo 5
      { ops := p3FnOps_1, ip := 364, codeSep := cs, stack := pushP3EF3 air1 (temps6 ++ dagIn),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 369, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 6) :: (temps6 ++ dagIn),
        altStack := altAir, controlStack := .loop 368 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 9 (by decide))
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 10 (by decide))
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 11 (by decide))
    apply rt_smallInt 6 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 12 (by decide))
    exact runsTo_begin _ rfl hact (p3_fn1_lt 368 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c9 13 (by decide)))
  have hloop8 := p3_fn1_loop8 tx idx cfg hcfg fn altAir cs ctrl hact temps6 dagIn (by omega) (by omega)
  rw [htemps6Len] at hloop8
  let keep20 : List ByteArray :=
    pushP3EF3 p1024gh (pushP3EF3 pm1gh (pushP3EF3 z1024_m1 (pushP3EF3 z1024 rest8)))
  let drop111 : List ByteArray :=
    p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 [] ++
    p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 [] ++
    pushP3EF3 l7.1 (pushP3EF3 pm1gh2 (pushP3EF3 p1024m1 []))
  have hdagSplit : dagIn = drop111 ++ keep20 := by
    have h1 := (hu51Split ((f2.extract 624 f2.size).extract 0 408) u51_a).1
    have h2 := (hu51Split ((f2.extract 144 f2.size).extract 0 408) base29).1
    change p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 u51_a = drop111 ++ keep20
    rw [h1]
    change p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 [] ++
      p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 base29 = drop111 ++ keep20
    rw [h2]
    dsimp only [drop111, base29, keep20]
    simp only [pushP3EF3, List.append_assoc, List.cons_append, List.nil_append]
  have hdrop111Len : drop111.length = 111 := by
    have h1 := (hu51Split ((f2.extract 624 f2.size).extract 0 408) u51_a).2
    have h2 := (hu51Split ((f2.extract 144 f2.size).extract 0 408) base29).2
    simp only [drop111, pushP3EF3, List.length_append, List.length_cons, List.length_nil, h1, h2]
  have hp3d : RunsTo 9
      { ops := p3FnOps_1, ip := 374, codeSep := cs, stack := encodeScriptNum 0 :: dagIn,
        altStack := altAir, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 383, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 111) :: (drop111 ++ keep20),
        altStack := altAir, controlStack := .loop 382 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hdagSplit]
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) = 9)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c9 19 (by decide))
    apply rt_fromAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 0 (by decide))
    apply rt_fromAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 1 (by decide))
    apply rt_fromAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 2 (by decide))
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 3 (by decide))
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 4 (by decide))
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 5 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x6f]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 6 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_111]
    exact runsTo_begin _ rfl hact (p3_fn1_lt 382 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c10 7 (by decide)))
  have hloop9 := p3_fn1_loop9 tx idx cfg hcfg fn altAir cs ctrl hact drop111 keep20 (by omega) (by omega)
  rw [hdrop111Len] at hloop9
  have hp3e : RunsTo 4
      { ops := p3FnOps_1, ip := 388, codeSep := cs, stack := encodeScriptNum 0 :: keep20,
        altStack := altAir, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 392, codeSep := cs, stack := pushP3EF3 air1 keep20,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 13 (by decide))
    apply rt_fromAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 14 (by decide))
    apply rt_fromAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 15 (by decide))
    apply rt_fromAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 16 (by decide))
    exact runsTo_refl _
  have hA := runsTo_trans hp3a (runsTo_trans hloop7 (runsTo_trans hp3b hdagRun))
  have hB := runsTo_trans hp3c (runsTo_trans hloop8 (runsTo_trans hp3d (runsTo_trans hloop9 hp3e)))
  refine ⟨hair1Can, ?_⟩
  apply rt_cast_cost ((fun x : Nat => (by simp only [Nat.add_assoc]; omega :
    (1242 + (910 + (1069 + (25 + x)))) +
    (5 + (30 + (9 + (555 + 4)))) = 3849 + x)) p3Fn1DagCost)
  exact runsTo_trans hA hB

/-- Final Plonky3 STARK AIR-vs-Quotient identity checked at `ip=550..555` of `fn[1]`:
    `aux * alpha^29 + air1 == (inv8 * qacc) * (zeta^1024 - 1) * (zeta - 1) * (zeta - g^{-1})`. -/
def p3Fn1AirQuotientEq (z1024 z1024_m1 pm1gh alpha air1 aux : P3EF3) (f2 : ByteArray) : Prop :=
  let l10 := p3Fn1Loop10 7 z1024 p3Fn1G0 P3EF3.one []
  let ps8 := l10.2.1 :: l10.2.2
  let qBuf := (f2.extract 1104 f2.size).extract 0 1080
  let qacc := (p3Fn1Loop11 ps8 qBuf p3Fn1G0Q P3EF3.one ⟨0, 0, 0⟩ z1024).2.2.2
  let rhs := P3EF3.mul (P3EF3.mul (P3EF3.scale qacc p3Fn1Inv8) z1024_m1) pm1gh
  let a2 := P3EF3.sq alpha
  let a4 := P3EF3.sq a2
  let a5 := P3EF3.mul alpha a4
  let a8 := P3EF3.sq a4
  let a13 := P3EF3.mul a5 a8
  let a16 := P3EF3.sq a8
  let a29 := P3EF3.mul a13 a16
  let lhs := P3EF3.add (P3EF3.mul aux a29) air1
  lhs.c0 = rhs.c0 ∧ lhs.c1 = rhs.c1 ∧ lhs.c2 = rhs.c2

/-- Phase 4 (`ip=392..562`): Input 1 `aux24` handoff, 8-chunk quotient recomposition (`loop10..11`),
    AIR == Quotient identity check, stack drain (`loop12`), and `OP_1`. -/
private theorem p3_fn1_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (air1 p1024gh pm1gh z1024_m1 z1024 alpha : P3EF3) (v3 v2 v1 v0 f2 : ByteArray)
    (inp1 : TxInput) (auxPre aux24 : ByteArray)
    (hair1C : air1.canonical) (hpm1ghC : pm1gh.canonical) (hz1024m1C : z1024_m1.canonical)
    (hz1024C : z1024.canonical) (halphaC : alpha.canonical) (hf2Sz : f2.size = 2256)
    (hinp1 : tx.inputs[1]? = some inp1)
    (hunlock1 : inp1.unlockingBytecode = auxPre ++ ByteArray.mk #[0x18] ++ aux24)
    (haux24Sz : aux24.size = 24) (hinp1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hauxC :
      let b1 := aux24.extract 8 aux24.size
      let b2 := b1.extract 8 b1.size
      (P3EF3.mk (decodeScriptNum (aux24.extract 0 8 ++ ByteArray.mk #[0]))
        (decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]))
        (decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0]))).canonical)
    (hid :
      let b1 := aux24.extract 8 aux24.size
      let b2 := b1.extract 8 b1.size
      let aux : P3EF3 :=
        ⟨decodeScriptNum (aux24.extract 0 8 ++ ByteArray.mk #[0]),
         decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]),
         decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0])⟩
      p3Fn1AirQuotientEq z1024 z1024_m1 pm1gh alpha air1 aux f2) :
    RunsTo 5868
      { ops := p3FnOps_1, ip := 392, codeSep := cs,
        stack := pushP3EF3 air1 (pushP3EF3 p1024gh (pushP3EF3 pm1gh
                  (pushP3EF3 z1024_m1 (pushP3EF3 z1024 (pushP3EF3 alpha [v3, v2, v1, v0, f2]))))),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 562, codeSep := cs, stack := [encodeScriptNum 1],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let b1 := aux24.extract 8 aux24.size
  let b2 := b1.extract 8 b1.size
  let aux : P3EF3 :=
    ⟨decodeScriptNum (aux24.extract 0 8 ++ ByteArray.mk #[0]),
     decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]),
     decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0])⟩
  have hunp3 : ∀ r, p3UnpackU64Push aux24 3 r = pushP3EF3 aux r := by
    intro r
    rw [p3rh_unpack_step, p3rh_unpack_step, p3rh_unpack_step, p3rh_unpack_zero]
    dsimp only [pushP3EF3, aux, b2, b1]
  change aux.canonical at hauxC
  change p3Fn1AirQuotientEq z1024 z1024_m1 pm1gh alpha air1 aux f2 at hid
  generalize hauxEq : aux = auxV at hauxC hid hunp3
  let s392 : List ByteArray :=
    pushP3EF3 air1 (pushP3EF3 p1024gh (pushP3EF3 pm1gh
      (pushP3EF3 z1024_m1 (pushP3EF3 z1024 (pushP3EF3 alpha [v3, v2, v1, v0, f2])))))
  have hsz_add : ∀ x y : ByteArray, (x ++ y).size = x.size + y.size := fun x y => by
    change (x ++ y).data.size = x.data.size + y.data.size; rw [ba_data_append, Array.size_append]
  have hu1Sz : inp1.unlockingBytecode.size = auxPre.size + 25 := by
    rw [hunlock1, hsz_add, hsz_add]; have : (ByteArray.mk #[0x18]).size = 1 := rfl; omega
  have htail25 : inp1.unlockingBytecode.extract (inp1.unlockingBytecode.size - 25) inp1.unlockingBytecode.size =
      ByteArray.mk #[0x18] ++ aux24 := by
    rw [show inp1.unlockingBytecode.size - 25 = auxPre.size from by omega]
    rw [hunlock1, p3rh_ba_append_assoc]
    exact p3rh_extract_append_right auxPre (ByteArray.mk #[0x18] ++ aux24)
  have htag1 : (ByteArray.mk #[0x18] ++ aux24).extract 0 1 = ByteArray.mk #[0x18] :=
    p3rh_extract_append_left (ByteArray.mk #[0x18]) aux24
  have hpay24 : (ByteArray.mk #[0x18] ++ aux24).extract 1 (ByteArray.mk #[0x18] ++ aux24).size = aux24 :=
    p3rh_extract_append_right (ByteArray.mk #[0x18]) aux24
  have hp4a : RunsTo 58
      { ops := p3FnOps_1, ip := 392, codeSep := cs, stack := s392,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 418, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 7) :: pushP3EF3 z1024
                  (encodeScriptNum p3Fn1G0 :: pushP3EF3 P3EF3.one (pushP3EF3 auxV s392)),
        altStack := alt, controlStack := .loop 417 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (2 + 10 * 3)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))) = 58)
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 17 (by decide))
    apply rt_inputBytecode hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 18 (by decide)) (fitsNum_small 1 (by decide)) hinp1 hinp1Le
    apply rt_size hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 19 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 20 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_25]
    apply rt_sub hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 21 (by decide))
      (p3rh_fits_nat inp1.unlockingBytecode.data.size (by change inp1.unlockingBytecode.size < 256 ^ 16; omega))
      (fitsNum_small 25 (by decide))
      (by rw [p3rh_sub_nat (by change 25 ≤ inp1.unlockingBytecode.size; omega)]; exact p3rh_fits_nat _ (by change inp1.unlockingBytecode.size - 25 < 256 ^ 16; omega))
    rw [p3rh_sub_nat (by change 25 ≤ inp1.unlockingBytecode.size; omega)]
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 22 (by decide))
      (p3rh_fits_nat _ (by change inp1.unlockingBytecode.size - 25 < 256 ^ 16; omega))
      (by change inp1.unlockingBytecode.size - 25 ≤ inp1.unlockingBytecode.size; omega)
    apply rt_nip hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 23 (by decide))
    rw [show inp1.unlockingBytecode.extract (inp1.unlockingBytecode.data.size - 25) inp1.unlockingBytecode.size = ByteArray.mk #[0x18] ++ aux24 from htail25]
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 24 (by decide))
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 25 (by decide)) (fitsNum_small 1 (by decide)) (by change 1 ≤ (ByteArray.mk #[0x18] ++ aux24).size; rw [hsz_add]; have : (ByteArray.mk #[0x18]).size = 1 := rfl; omega)
    rw [htag1, hpay24]
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 26 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 27 (by decide)) (by decide) (by decide)
    apply rt_eqVerify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 28 (by decide)) rfl
    apply rt_smallInt 11 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 29 (by decide))
    rw [p3rh_enc_11]
    apply rt_invoke cert_p3_fn69 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 30 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
      ⟨hcfg, rfl, rfl, 3, aux24, s392, by decide, by decide, by omega, rfl, rfl, rfl⟩
    rw [hunp3 s392]
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 31 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 32 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 33 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 9) _ hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 34 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_g0]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 35 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_21]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 36 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 37 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_21]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 38 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c10 39 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_21]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 0 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 1 (by decide))
    exact runsTo_begin _ rfl hact (p3_fn1_lt 417 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c11 2 (by decide)))
  have honeC : P3EF3.one.canonical := ⟨⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
  have hzeroC : (⟨0, 0, 0⟩ : P3EF3).canonical := ⟨⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
  have hloop10 := p3_fn1_loop10 tx idx cfg hcfg fn htbl cs ctrl hact
    7 z1024 p3Fn1G0 P3EF3.one (pushP3EF3 auxV s392) [] alt (by decide) (by decide) hz1024C p3rh_consts_canon.2.2.1 honeC
  dsimp only at hloop10
  have hl10P := p3Fn1Loop10_props 7 z1024 p3Fn1G0 P3EF3.one [] p3rh_consts_canon.2.2.1 honeC (by intro _ h; cases h)
  dsimp only at hl10P
  unfold p3Fn1AirQuotientEq at hid; dsimp only at hid
  generalize hl10Eq : p3Fn1Loop10 7 z1024 p3Fn1G0 P3EF3.one [] = l10 at hloop10 hl10P hid
  let ps8 := l10.2.1 :: l10.2.2
  have hps8Len : ps8.length = 8 := by simp only [ps8, List.length_cons, hl10P.2.2.1, List.length_nil]
  have hps8C : ∀ p ∈ ps8, p.canonical := by
    intro p hp; dsimp only [ps8] at hp
    cases hp with | head => exact hl10P.2.1 | tail _ h => exact hl10P.2.2.2 p h
  let qBuf := (f2.extract 1104 f2.size).extract 0 1080
  have hqBufSz : qBuf.size = 1080 := by
    have h1 : (f2.extract 1104 f2.size).size = 1152 := by rw [ba_size_extract _ _ _ (by omega)]; omega
    rw [ba_size_extract _ _ _ (by decide)]; omega
  have hp4b : RunsTo 30
      { ops := p3FnOps_1, ip := 423, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 z1024 (encodeScriptNum l10.1 :: pushP3EF3 l10.2.1 (pushP3EF3 auxV s392)),
        altStack := pushP3EF3List l10.2.2 alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 453, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 8) :: qBuf :: encodeScriptNum p3Fn1G0Q ::
                 pushP3EF3 P3EF3.one (pushP3EF3 ⟨0, 0, 0⟩ (pushP3EF3 z1024 (pushP3EF3 auxV s392))),
        altStack := pushP3EF3List ps8 alt, controlStack := .loop 452 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))) = 30)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 8 (by decide))
    apply rt_smallInt 6 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 9 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 10 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 11 (by decide))
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 12 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 13 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 14 (by decide))
    apply rt_smallInt 4 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 15 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 16 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_toAlt hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 17 (by decide))
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 18 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 19 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 20 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 21 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 22 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 23 (by decide)) (by decide) (by decide)
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 24 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 25 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 26 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 9) _ hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 27 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_g0q]
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 28 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_35]
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 29 (by decide)) (fitsNum_small 35 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x50, 0x04]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 30 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_1104]
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 31 (by decide)) (fitsNum_small 1104 (by decide)) (by change 1104 ≤ f2.size; omega)
    apply rt_nip hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 32 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x38, 0x04]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 33 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_1080]
    apply rt_split hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 34 (by decide)) (fitsNum_small 1080 (by decide))
      (by change 1080 ≤ (f2.extract 1104 f2.size).size; rw [ba_size_extract _ _ _ (by omega)]; omega)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 35 (by decide))
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c11 36 (by decide))
    exact runsTo_begin _ rfl hact (p3_fn1_lt 452 (by decide)) (p3rh_get_eq rfl _ _ _ (p3Fn1_op_c11 37 (by decide)))
  have hloop11 := p3_fn1_loop11 tx idx cfg hcfg fn htbl cs ctrl hact
    ps8 qBuf p3Fn1G0Q P3EF3.one ⟨0, 0, 0⟩ z1024 (pushP3EF3 auxV s392) alt
    (by rw [hps8Len]; decide) (by rw [hps8Len]; decide) (by rw [hps8Len, hqBufSz])
    p3rh_consts_canon.2.2.2.1 honeC hzeroC hz1024C hps8C
  rw [hps8Len] at hloop11
  dsimp only at hloop11
  have hqaccC : (p3Fn1Loop11 ps8 qBuf p3Fn1G0Q P3EF3.one ⟨0, 0, 0⟩ z1024).2.2.2.canonical :=
    p3Fn1Loop11_canon ps8 qBuf p3Fn1G0Q P3EF3.one ⟨0, 0, 0⟩ z1024 honeC hzeroC
  generalize hl11Eq : p3Fn1Loop11 ps8 qBuf p3Fn1G0Q P3EF3.one ⟨0, 0, 0⟩ z1024 = l11 at hloop11 hqaccC hid
  have hscQ := p3rh_scale_pre hqaccC p3rh_consts_canon.2.2.2.2.1
  let qSc := P3EF3.scale l11.2.2.2 p3Fn1Inv8
  have hqScC : qSc.canonical := p3rh_ef3_scale_canon _ _
  let qSc1 := P3EF3.mul qSc z1024_m1
  have hqSc1C : qSc1.canonical := p3ef3_mul_canon _ _
  let rhs := P3EF3.mul qSc1 pm1gh
  have hrhsC : rhs.canonical := p3ef3_mul_canon _ _
  let a2 := P3EF3.sq alpha
  let a4 := P3EF3.sq a2
  let a5 := P3EF3.mul alpha a4
  let a8 := P3EF3.sq a4
  let a13 := P3EF3.mul a5 a8
  let a16 := P3EF3.sq a8
  let a29 := P3EF3.mul a13 a16
  have ha2C : a2.canonical := p3ef3_mul_canon _ _
  have ha4C : a4.canonical := p3ef3_mul_canon _ _
  have ha5C : a5.canonical := p3ef3_mul_canon _ _
  have ha8C : a8.canonical := p3ef3_mul_canon _ _
  have ha13C : a13.canonical := p3ef3_mul_canon _ _
  have ha16C : a16.canonical := p3ef3_mul_canon _ _
  have ha29C : a29.canonical := p3ef3_mul_canon _ _
  let auxA29 := P3EF3.mul auxV a29
  have hauxA29C : auxA29.canonical := p3ef3_mul_canon _ _
  have haddPre := p3rh_add_pre hauxA29C hair1C
  let lhs := P3EF3.add auxA29 air1
  have hlhsC : lhs.canonical := p3rh_ef3_add_canon _ _
  let rem8 : List ByteArray := pushP3EF3 p1024gh [v3, v2, v1, v0, f2]
  have hp4c : RunsTo 859
      { ops := p3FnOps_1, ip := 458, codeSep := cs,
        stack := encodeScriptNum 0 :: l11.1 :: encodeScriptNum l11.2.1 ::
                 pushP3EF3 l11.2.2.1 (pushP3EF3 l11.2.2.2 (pushP3EF3 z1024 (pushP3EF3 auxV s392))),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 556, codeSep := cs, stack := rem8,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 73) + (1 + ((1 + 73) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 154) + (1 + ((1 + 6) + (1 + ((1 + 154) + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 6) + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 21) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 859)
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 3 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 4 (by decide)) (by decide) (by decide)
    apply rt_eqVerify hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 5 (by decide)) hloop11.2
    apply rt_smallInt 9 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 6 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 7 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 8 (by decide))
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 9 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 10 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 11 (by decide))
    apply rt_smallInt 7 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 12 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 13 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 14 (by decide))
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 15 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 16 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 17 (by decide))
    apply rt_rot hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 18 (by decide))
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 19 (by decide))
    apply rt_nip hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 20 (by decide))
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 21 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 22 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_20]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 23 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 24 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 25 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_19]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 26 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 27 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 28 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_18]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 29 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_drop hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 30 (by decide))
    apply rt_push (.direct 8) _ hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 31 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_inv8]
    apply rt_smallInt 9 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 32 (by decide))
    rw [p3rh_enc_9]
    apply rt_invoke cert_p3_fn101 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 33 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
      ⟨hcfg, htbl, rfl, rfl, rfl, l11.2.2.2, p3Fn1Inv8, _,
       hscQ.1, hscQ.2.1, hscQ.2.2.1, hscQ.2.2.2.1, hscQ.2.2.2.2.1, hscQ.2.2.2.2.2.1,
       hscQ.2.2.2.2.2.2.1, hscQ.2.2.2.2.2.2.2.1, hscQ.2.2.2.2.2.2.2.2.1, hscQ.2.2.2.2.2.2.2.2.2, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 34 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 35 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 36 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 37 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 38 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c12 39 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 0 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 1 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, qSc, z1024_m1, _, hqScC, hz1024m1C, rfl, rfl⟩
    apply rt_smallInt 14 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 2 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 3 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 14 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 4 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 5 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 14 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 6 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 7 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 8 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 9 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, qSc1, pm1gh, _, hqSc1C, hpm1ghC, rfl, rfl⟩
    apply rt_smallInt 14 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 10 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 11 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 14 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 12 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 13 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 14 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 14 (by decide))
    apply rt_pick hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 15 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 16 (by decide))
    rw [p3rh_enc_5]
    apply rt_invoke cert_p3_fn100 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 17 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 18 (by decide))
    rw [p3rh_enc_5]
    apply rt_invoke cert_p3_fn100 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 19 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
      ⟨hcfg, htbl, rfl, rfl, rfl, a2, _, ha2C, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 20 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 21 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 22 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 23 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 24 (by decide)) (by decide) (by decide)
    rw [p3rh_enc_17]
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 25 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 1) p3FnId_72 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn72 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 27 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_72) decode_p3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, a4, alpha, _, ha4C, halphaC, rfl, rfl⟩
    apply rt_smallInt 10 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 28 (by decide))
    rw [p3rh_enc_10]
    apply rt_invoke cert_p3_fn96 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 29 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
    apply rt_push (.direct 1) p3FnId_72 hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn72 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 31 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_72) decode_p3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, a8, a5, _, ha8C, ha5C, rfl, rfl⟩
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 32 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 33 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, a13, a16, _, ha13C, ha16C, rfl, rfl⟩
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 34 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 35 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 36 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 37 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 38 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c13 39 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 10 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 0 (by decide))
    rw [p3rh_enc_10]
    apply rt_invoke cert_p3_fn96 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 1 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
    apply rt_smallInt 1 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 2 (by decide))
    rw [p3rh_enc_1]
    apply rt_invoke cert_p3_fn12 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 3 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
      ⟨hcfg, rfl, rfl, rfl, auxV, a29, _, hauxC, ha29C, rfl, rfl⟩
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 4 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 5 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 6 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 7 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 8 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 9 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 16 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 10 (by decide))
    rw [p3rh_enc_16]
    apply rt_invoke cert_p3_fn21 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 11 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_21) decode_p3FnBody_21
      ⟨hcfg, rfl, rfl, rfl, auxA29, air1, _,
       haddPre.1, haddPre.2.1, haddPre.2.2.1, haddPre.2.2.2.1, haddPre.2.2.2.2.1, haddPre.2.2.2.2.2.1,
       haddPre.2.2.2.2.2.2.1, haddPre.2.2.2.2.2.2.2.1, haddPre.2.2.2.2.2.2.2.2.1,
       haddPre.2.2.2.2.2.2.2.2.2.1, haddPre.2.2.2.2.2.2.2.2.2.2.1, haddPre.2.2.2.2.2.2.2.2.2.2.2, rfl, rfl⟩
    apply rt_rot hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 12 (by decide))
    apply rt_smallInt 5 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 13 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 14 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_numEqVerify hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 15 (by decide)) (p3rh_fits_fp hlhsC.1) (p3rh_fits_fp hrhsC.1) hid.1
    apply rt_swap hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 16 (by decide))
    apply rt_smallInt 3 hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 17 (by decide))
    apply rt_roll hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 18 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_numEqVerify hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 19 (by decide)) (p3rh_fits_fp hlhsC.2.1) (p3rh_fits_fp hrhsC.2.1) hid.2.1
    apply rt_numEqVerify hcfg hact (p3_fn1_lt _ (by decide)) (p3Fn1_op_c14 20 (by decide)) (p3rh_fits_fp hrhsC.2.2) (p3rh_fits_fp hlhsC.2.2) hid.2.2.symm
    exact runsTo_refl _
  have hrem8Len : rem8.length = 8 := rfl
  have hloop12 := p3_fn1_loop12 tx idx cfg hcfg fn alt cs ctrl hact rem8 (by rw [hrem8Len]; decide) (by rw [hrem8Len]; decide)
  rw [hrem8Len] at hloop12
  apply rt_cast_cost (by omega :
    58 + (1071 + (30 + (3816 + (859 + (4 * 8 + 2))))) = 5868)
  exact runsTo_trans hp4a (runsTo_trans hloop10 (runsTo_trans hp4b (runsTo_trans hloop11.1 (runsTo_trans hp4c hloop12))))

/-! ## Master `ROLE_HEAD` Validity Predicate & Certified `fn[1]` (`id=0x03e8 = 1000`, 562 ops) -/

/-- **Pure Mathematical Validity Predicate for Input 0 `ROLE_HEAD` (`fn[1]`):**
    Completely free of VM-execution existentials (`P3Fn1AirDagRun` fully eliminated)!
    Binds transaction outputs (`f6`), Fiat-Shamir transcript (`fn[42]`), DEEP summary (`f4`),
    vanishing non-degeneracy (`z1024 ≠ ±1`), deterministically evaluates all 5 concrete AIR
    constraint DAG chunks (`p3Fn1Air1Eval`), checks Input 1 `ROLE_CODE` `aux24` handoff,
    and verifies the final Plonky3 STARK AIR-vs-Quotient identity. -/
def P3RoleHeadValid (tx : Tx) (h : ByteArray) : Prop :=
  h.size = 9803 ∧
  1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
  (∀ i, i < tx.outputs.size → ∀ o, tx.outputs[i]? = some o → OkCtxOutput o) ∧
  (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  let s9 := s8.extract 8 s8.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f2 := s2.extract 0 2256
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  let f5 := s5.extract 0 32
  let f6 := s6.extract 0 32
  let f7 := s7.extract 0 8
  let f8 := s8.extract 0 8
  f6 = p3Fn1HashOutputs tx.outputs ∧
  p3TranscriptValid f0 f2 f7 f3 f8 f1 s9 f5 f6 ∧
  p3Fn1BlocksCanon 94 f2 ∧
  let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 s9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: [f4]))
  let qs17 := p3Fn1QueryInts 17 tr.pow2Dig tr.pow2Buf []
  p3Fn1Phase2Eq qs17 tr.beta1 tr.beta0 tr.zeta f2 f4 ∧
  let z32 := P3EF3.pow2k tr.zeta 5
  let z1024 := P3EF3.pow2k z32 5
  let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
  let z_m1 : P3EF3 := ⟨fpSub tr.zeta.c0 1, tr.zeta.c1, tr.zeta.c2⟩
  let z_mGH : P3EF3 := ⟨fpSub tr.zeta.c0 p3ShiftGH, tr.zeta.c1, tr.zeta.c2⟩
  let pm1gh := P3EF3.mul z_m1 z_mGH
  ((fpSub z1024.c0 1 != 0) || (z1024.c1 != 0) || (z1024.c2 != 0)) = true ∧
  (((z1024.c0 + 1) % P != 0) || (z1024.c1 != 0) || (z1024.c2 != 0)) = true ∧
  let f5_1 := f5.extract 8 f5.size
  let f5_2 := f5_1.extract 8 f5_1.size
  let f5_3 := f5_2.extract 8 f5_2.size
  let u0 : Int := Int.ofNat (decodeNatLE (f5.extract 0 8).data.toList)
  let u1 : Int := Int.ofNat (decodeNatLE (f5_1.extract 0 8).data.toList)
  let u2 : Int := Int.ofNat (decodeNatLE (f5_2.extract 0 8).data.toList)
  let u3 : Int := Int.ofNat (decodeNatLE (f5_3.extract 0 8).data.toList)
  let air1 := p3Fn1Air1Eval u0 u1 u2 u3 (p3Fn1InitEf42 tr.zeta tr.alpha f2)
  ∃ (inp1 : TxInput) (auxPre aux24 : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode = auxPre ++ ByteArray.mk #[0x18] ++ aux24 ∧
    aux24.size = 24 ∧ inp1.unlockingBytecode.size ≤ 10000 ∧
    let b1 := aux24.extract 8 aux24.size
    let b2 := b1.extract 8 b1.size
    let aux : P3EF3 :=
      ⟨decodeScriptNum (aux24.extract 0 8 ++ ByteArray.mk #[0]),
       decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]),
       decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0])⟩
    aux.canonical ∧
    p3Fn1AirQuotientEq z1024 z1024_m1 pm1gh tr.alpha air1 aux f2

private theorem p3rh_decodeNatLE_u64_lt (bs : ByteArray) (hsz : bs.size = 8) :
    0 ≤ Int.ofNat (decodeNatLE bs.data.toList) ∧ Int.ofNat (decodeNatLE bs.data.toList) < (2 ^ 64 : Int) := by
  have hlt : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have h := decodeNatLE_lt_256_pow bs.data.toList
    have hlen : bs.data.toList.length = 8 := hsz
    rw [hlen] at h; exact h
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have h256 : (256 ^ 8 : Nat) = 2 ^ 64 := by decide
  rw [h256] at hlt
  exact Int.ofNat_lt.mpr hlt

/-- **Certified `fn[1]` (`id=0x03e8 = 1000`, Input 0 `ROLE_HEAD`, exact `45865 + 43 * tx.outputs.size` steps):**
    100% pure-kernel certification of Input 0 `ROLE_HEAD` of `d28-p2-1tx-cap5` with ZERO
    uninterpreted VM-execution existentials! -/
theorem cert_p3_fn1 :
    FnSpec p3FnOps_1 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 45865 + 43 * tx.outputs.size ∧
      ∃ (h : ByteArray),
        P3RoleHeadValid tx h ∧
        sin = [h] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, h, hv, rfl, rfl⟩
  unfold P3RoleHeadValid at hv; dsimp only at hv
  rcases hv with ⟨hhSz, hn1, hnFit, hokOut, hserSz, hctxEq, htrValid, hf2Can, hf4Eq, hne1, hnem1,
                  inp1, auxPre, aux24, hinp1, hunlock1, haux24Sz, hinp1Le, hauxC, hid⟩
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  let s9 := s8.extract 8 s8.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f2 := s2.extract 0 2256
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  let f5 := s5.extract 0 32
  let f6 := s6.extract 0 32
  let f7 := s7.extract 0 8
  let f8 := s8.extract 0 8
  have hs1 : s1.size = 6731 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs5 : s5.size = 88 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf2Sz : f2.size = 2256 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf5Sz : f5.size = 32 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hqDef : ∀ a0 a2 a7 a3 a8 a1 a9 a5 a6 base,
      let t := p3TranscriptEval a0 a2 a7 a3 a8 a1 a9 a5 a6 base
      t.qStack = (p3SqueezeQueries 17 t.pow2Dig t.pow2Buf
        (pushP3EF3 t.beta1 (pushP3EF3 t.beta0 (pushP3EF3 t.zeta (pushP3EF3 t.alpha base))))).2.2 := by
    intro a0 a2 a7 a3 a8 a1 a9 a5 a6 base
    unfold p3TranscriptEval
    dsimp only [P3TranscriptOut.qStack, P3TranscriptOut.pow2Dig, P3TranscriptOut.pow2Buf,
      P3TranscriptOut.beta1, P3TranscriptOut.beta0, P3TranscriptOut.zeta, P3TranscriptOut.alpha, pushP3EF3]
  have hd := hqDef f0 f2 f7 f3 f8 f1 s9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: [f4]))
  dsimp only at hd
  have htrC := p3rh_tr_all_canon f0 f2 f7 f3 f8 f1 s9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: [f4])) htrValid
  dsimp only at htrC
  have hP1 := p3_fn1_phase1 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    h hhSz hn1 hnFit hokOut hserSz hctxEq htrValid
  dsimp only at hP1
  generalize htrEq : p3TranscriptEval f0 f2 f7 f3 f8 f1 s9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: [f4])) = tr at htrC hd hP1 hf4Eq hne1 hnem1 hid
  let qs17 := p3Fn1QueryInts 17 tr.pow2Dig tr.pow2Buf []
  have hqsP := p3Fn1QueryInts_props 17 tr.pow2Dig tr.pow2Buf [] (by intro _ h; cases h)
  have hqsLen : qs17.length = 17 := by dsimp only [qs17]; rw [hqsP.1]; rfl
  let f5_1 := f5.extract 8 f5.size
  let f5_2 := f5_1.extract 8 f5_1.size
  let f5_3 := f5_2.extract 8 f5_2.size
  have hf5_1Sz : f5_1.size = 24 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf5_2Sz : f5_2.size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf5_3Sz : f5_3.size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  let u0 : Int := Int.ofNat (decodeNatLE (f5.extract 0 8).data.toList)
  let u1 : Int := Int.ofNat (decodeNatLE (f5_1.extract 0 8).data.toList)
  let u2 : Int := Int.ofNat (decodeNatLE (f5_2.extract 0 8).data.toList)
  let u3 : Int := Int.ofNat (decodeNatLE (f5_3.extract 0 8).data.toList)
  have hu0 : 0 ≤ u0 ∧ u0 < (2 ^ 64 : Int) := p3rh_decodeNatLE_u64_lt _ (by rw [ba_size_extract _ _ _ (by decide)]; omega)
  have hu1 : 0 ≤ u1 ∧ u1 < (2 ^ 64 : Int) := p3rh_decodeNatLE_u64_lt _ (by rw [ba_size_extract _ _ _ (by decide)]; omega)
  have hu2 : 0 ≤ u2 ∧ u2 < (2 ^ 64 : Int) := p3rh_decodeNatLE_u64_lt _ (by rw [ba_size_extract _ _ _ (by decide)]; omega)
  have hu3 : 0 ≤ u3 ∧ u3 < (2 ^ 64 : Int) := p3rh_decodeNatLE_u64_lt _ (by rw [ba_size_extract _ _ _ (by decide)]; omega)
  let v0 := encodeScriptNum u0
  let v1 := encodeScriptNum u1
  let v2 := encodeScriptNum u2
  let v3 := encodeScriptNum u3
  have htrStack : tr.qStack =
      qs17.map encodeScriptNum ++
        pushP3EF3 tr.beta1 (pushP3EF3 tr.beta0 (pushP3EF3 tr.zeta (pushP3EF3 tr.alpha [v3, v2, v1, v0, f2, f4]))) := by
    have h4 : p3TrUnpackU64Push f5 4 (f2 :: [f4]) = [v3, v2, v1, v0, f2, f4] := by
      rw [p3rh_trUnpack_step, p3rh_trUnpack_step, p3rh_trUnpack_step, p3rh_trUnpack_step, p3rh_trUnpack_zero]
    have hq := p3Fn1QueryInts_eq 17 tr.pow2Dig tr.pow2Buf []
      (pushP3EF3 tr.beta1 (pushP3EF3 tr.beta0 (pushP3EF3 tr.zeta (pushP3EF3 tr.alpha [v3, v2, v1, v0, f2, f4]))))
    simp only [List.map_nil, List.nil_append] at hq
    rw [hd, h4]
    exact hq
  rw [htrStack] at hP1
  have hP2 := p3_fn1_phase2 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    qs17 tr.beta1 tr.beta0 tr.zeta tr.alpha v3 v2 v1 v0 f2 f4
    hqsLen hqsP.2 htrC.2.2.2 htrC.2.2.1 htrC.2.1 hf2Sz hf2Can hf4Eq
  have hP3 := p3_fn1_phase3 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    tr.zeta tr.alpha u0 u1 u2 u3 f2 htrC.2.1 htrC.1 hf2Sz hf2Can hu0 hu1 hu2 hu3 hne1 hnem1
  dsimp only at hP3
  let air1 := p3Fn1Air1Eval u0 u1 u2 u3 (p3Fn1InitEf42 tr.zeta tr.alpha f2)
  let z32 := P3EF3.pow2k tr.zeta 5
  let z1024 := P3EF3.pow2k z32 5
  let z1024_m1 : P3EF3 := ⟨fpSub z1024.c0 1, z1024.c1, z1024.c2⟩
  let z_m1 : P3EF3 := ⟨fpSub tr.zeta.c0 1, tr.zeta.c1, tr.zeta.c2⟩
  let z_mGH : P3EF3 := ⟨fpSub tr.zeta.c0 p3ShiftGH, tr.zeta.c1, tr.zeta.c2⟩
  let pm1gh := P3EF3.mul z_m1 z_mGH
  let p1024gh := P3EF3.mul z1024_m1 z_mGH
  have hz32C : z32.canonical := p3rh_ef3_pow2k_canon tr.zeta 5 htrC.2.1
  have hz1024C : z1024.canonical := p3rh_ef3_pow2k_canon z32 5 hz32C
  have hz1024m1C : z1024_m1.canonical := ⟨p3rh_fpSub_canon _ _, hz1024C.2.1, hz1024C.2.2⟩
  have hpm1ghC : pm1gh.canonical := p3ef3_mul_canon _ _
  have hP4 := p3_fn1_phase4 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    air1 p1024gh pm1gh z1024_m1 z1024 tr.alpha v3 v2 v1 v0 f2
    inp1 auxPre aux24 hP3.1 hpm1ghC hz1024m1C hz1024C htrC.1 hf2Sz
    hinp1 hunlock1 haux24Sz hinp1Le hauxC hid
  rw [show p3FnOps_1.size = 562 from p3FnOps_1_size]
  apply rt_cast_cost (by unfold p3Fn1DagCost; omega :
    (1443 + 43 * tx.outputs.size) + (24570 + ((3849 + p3Fn1DagCost) + 5868)) =
    45865 + 43 * tx.outputs.size)
  exact runsTo_trans hP1 (runsTo_trans hP2 (runsTo_trans hP3.2 hP4))

end CashVM.Plonky3D28Cert
