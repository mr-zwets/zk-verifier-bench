import CashVM.MiniVmV3CertAirCore
import CashVM.MiniVmV3CertEqShift
import CashVM.MiniVmV2CertW0

/-!
# CashVM.MiniVmV3Spec

Pure mathematical specifications for the universal 4-program 84-constraint zkVM verifier
**`minivm-v3`** (`code/R.hex` = 70 B, `code/blob1.hex` = 8,324 B, 90 `OP_DEFINE`s):
- `evalMinivmV3W0Spec` (`fn85`): WHIR `M_0 = 13` analytic column/row weight for 54 witness columns
  (`32` base + `22` digit columns), `N_NEXT = 11` shifted columns, and block-spread Libra masks
- `MiniVmV3RoleCodeValid` (`fn88`, Input 1): cross-input `AUX48 = encodeEF3_24(air62) ++ encodeEF3_24(w0)`
- `MiniVmV3RoleT0Valid` (`fn89`, Inputs 2 & 3): dual-shard checked zero-pad (`4800 B` / `4352 B`),
  height-19 pruned Merkle multiproof against `rt0`, and base-folding vs `FINAL_EVAL` polynomial checks

(`evalMinivmV3Air62Spec` and `evalMinivmV3Air84Spec` are defined in `CashVM.MiniVmV3CertAirCore`.)

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Spec

open CashVM CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Spec
open CashVM.MiniVmV2Spec CashVM.MiniVmV3Cert

/-- Pure `EF3` mathematical specification of `minivm-v3` WHIR `W_0(z)` (`mv3FnBody_85`, 810 ops):
    `M_0 = 13`, 54 witness columns (`32` base columns in half `z_0 = 0`, `22` digit columns in
    half `z_0 = 1`), `N_NEXT = 11` shifted columns, and degree-8 zerocheck + degree-2 shift
    block-spread Libra masks in quadrant `(z_0 = 1, z_1 = 1)` with `laneW(z_2, z_3)`. -/
def evalMinivmV3W0Spec (z rZc rSh : List EF3) (gamma beta eta : EF3) : EF3 :=
  let getZ i := z.getD i EF3.zero
  let getR i := rZc.getD i EF3.zero
  let getRp i := rSh.getD i EF3.zero
  -- 1. Lower 32 witness columns (z_0 = 0): `colWGammaLo32` on `z[7..12)`
  let g1 := EF3.sq gamma
  let g2 := EF3.sq g1
  let g3 := EF3.sq g2
  let g4 := EF3.sq g3
  let g5 := EF3.sq g4
  let cG1 := colwStepEF3 EF3.one gamma (getZ 7)
  let cG2 := colwStepEF3 cG1 g1 (getZ 8)
  let cG3 := colwStepEF3 cG2 g2 (getZ 9)
  let cG4 := colwStepEF3 cG3 g3 (getZ 10)
  let colWLo32 := colwStepEF3 cG4 g4 (getZ 11)
  -- 2. Upper 22 digit witness columns (z_0 = 1): `g^32 * ((1-z_8) + g*z_8) * colWBeta11(g^2, z_9..z_12)`
  let b11Hi := colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)
  let colWHi22 := EF3.mul (colwStepEF3 g5 gamma (getZ 8)) (EF3.add b11Hi.1 b11Hi.2)
  let hiTerm := EF3.mul (EF3.mul (EF3.mul colWHi22 (getZ 0)) (ef3EqBit (getR 6) (getZ 1)))
    (ef3EqBit (getR 0) (getZ 7))
  let loTerm := EF3.mul (EF3.mul (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))) (ef3EqBit (getR 0) (getZ 1)))
    (ef3EqBit (getR 6) (getZ 12))
  let termA := EF3.mul (EF3.add hiTerm loTerm)
    (evalEqListEF3 [getR 1, getR 2, getR 3, getR 4, getR 5]
                   [getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
  -- 3. Shift columns (`N_NEXT = 11`, `z_0 = 0, z_11 = 0`)
  let b11Sh := colWBeta11CoreEF3 beta (getZ 7) (getZ 8) (getZ 9) (getZ 10)
  let colWSh := EF3.add b11Sh.1 b11Sh.2
  let shPre := EF3.mul (EF3.mul (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0)))
    (EF3.oneMinus (getZ 11))) (ef3EqBit (getRp 6) (getZ 12))
  let termB := EF3.mul shPre
    (evalEqListEF3 [getRp 0, getRp 1, getRp 2, getRp 3, getRp 4, getRp 5]
                   [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
  let witVal := EF3.add termA termB
  -- 4. 6-variable equality tensor `eq6` on `z[6..12)` (identical to `minivm-v2`)
  let eq6 := eqTensorEF3 [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  let e j := eq6.getD (63 - j) EF3.zero
  let eq0 := e 0
  let sumZc := EF3.oneMinus
    (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
  let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (e (i + 1))) EF3.zero
  let dotSh := (List.range 7).foldl
    (fun acc j =>
      let rj := getRp j
      EF3.add acc (EF3.mul rj (EF3.add (EF3.mul rj (e (2 * j + 2))) (e (2 * j + 1)))))
    EF3.zero
  let dotZc := (List.range 7).foldl
    (fun acc j =>
      let rj := getR j
      let poly := [8, 7, 6, 5, 4, 3, 2, 1].foldl
        (fun h d => EF3.add (EF3.mul rj h) (e (8 * j + d))) EF3.zero
      EF3.add acc (EF3.mul rj poly))
    EF3.zero
  -- 5. Powers `eta^2..eta^5` and combined Libra mask term (`z_0 = 1, z_1 = 1, z_4 = z_5 = 0`)
  let eta2 := EF3.sq eta
  let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta
  let eta5 := EF3.mul eta4 eta
  let zcMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2)
    (EF3.mul (EF3.add eq0 dotZc) eta3)
  let shMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4)
    (EF3.mul (EF3.add eq0 dotSh) eta5)
  let libraCore := EF3.add (EF3.mul zcMask (EF3.oneMinus (getZ 12))) (EF3.mul shMask (getZ 12))
  let libraScaled := EF3.mul
    (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5)))
      (getZ 0))
    (getZ 1)
  -- 6. Cubic extension basis spread `laneW(z_2, z_3)`
  let u := EF3.oneMinus (getZ 2)
  let v := EF3.oneMinus (getZ 3)
  let uv := EF3.mul u v
  let laneW := EF3.add uv
    (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.sub v uv)) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
  EF3.add (EF3.mul libraScaled laneW) witVal

/-- **Complete mathematical specification of shipped `minivm-v3` `ROLE_CODE` (`mv3FnBody_88`, Input 1):**
    Verifies Input-0 framing of `shared` (`offset 7568/7571`), `next` (`264 B` at `1824..2088`),
    `col` (`768 B` at `2112..2880`), `dig` (`528 B` at `2880..3408`), `prog320` (`320 B` at `101..421`),
    `stateIn` (`32 B` at `34..66`), `stateOut` (`32 B` at `66..98`), canonicality of every `EF3` / `F_p`
    witness input, and exact equality of `aux48[0..24)` with `encodeEF3_24 (evalMinivmV3Air62Spec ...)`
    and `aux48[24..48)` with `encodeEF3_24 (evalMinivmV3W0Spec ...)`! -/
def MiniVmV3RoleCodeValid (tx : Tx) (aux48 : ByteArray) : Prop :=
  aux48.size = 48 ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    7571 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 7568 7569 = ByteArray.mk #[0x4d] ∧
    let len2   := inp0.unlockingBytecode.extract 7569 7571
    let shared := inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size
    decodeNatLE len2.data.toList = shared.size ∧
    776 ≤ shared.size ∧
    let z        := shared.extract 32 344
    let r        := shared.extract 344 512
    let rp       := shared.extract 512 680
    let alB      := shared.extract 680 704
    let gm       := shared.extract 704 728
    let bt       := shared.extract 728 752
    let et       := shared.extract 752 776
    let next     := inp0.unlockingBytecode.extract 1824 2088
    let col      := inp0.unlockingBytecode.extract 2112 2880
    let dig      := inp0.unlockingBytecode.extract 2880 3408
    let prog320  := inp0.unlockingBytecode.extract 101 421
    let stateIn  := inp0.unlockingBytecode.extract 34 66
    let stateOut := inp0.unlockingBytecode.extract 66 98
    let alpha    := decodeEF3_24 alB
    alpha.canonical ∧
    (∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 7,  (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 7,  (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k))) ∧
    (∀ k < 4,  FpCanon (readU64LEInt stateIn (8 * k))) ∧
    (∀ k < 4,  FpCanon (readU64LEInt stateOut (8 * k))) ∧
    (decodeEF3_24 gm).canonical ∧ (decodeEF3_24 bt).canonical ∧ (decodeEF3_24 et).canonical ∧
    let airV := evalMinivmV3Air62Spec (decodeEF3List r 7) (decodeEF3List col 32)
                  (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha
    let w0V  := evalMinivmV3W0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
                  (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
    encodeEF3_24 airV = aux48.extract 0 24 ∧
    encodeEF3_24 w0V  = aux48.extract 24 48

/-- **Complete mathematical specification of shipped `minivm-v3` `ROLE_T0` (`mv3FnBody_89`, Inputs 2 & 3):**
    Verifies dual-shard non-malleable zero-padding (`4800 B` on Input 2, `4352 B` on Input 3),
    Input-0 `shared@7568/7571` & `a_final@4152..7224` framing, height-19 pruned Merkle multiproof
    against `rt0`, canonical `alphas0`, `a_final`, and leaf lanes, and for EVERY query `i < m`
    in the shard, exact equality `foldT0BaseK6EF3 · (u_i^{127} · 64^{-1}) = evalPoly128EF3 aFinal u_i`. -/
def MiniVmV3RoleT0Valid (tx : Tx) (idx : Nat) (pad sibs leaves : ByteArray) : Prop :=
  idx < 2 ^ 31 ∧
  let padTarget := miniVmRoleT0PadTarget idx
  sibs.size ≤ padTarget ∧
  pad = zeroBytes (padTarget - sibs.size) ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    7571 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 7568 7569 = ByteArray.mk #[0x4d] ∧
    let len2 := inp0.unlockingBytecode.extract 7569 7571
    let shared := inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size
    decodeNatLE len2.data.toList = shared.size ∧
    777 ≤ shared.size ∧
    let qCount := decodeNatLE (shared.extract 776 777).data.toList
    9 ≤ qCount ∧
    777 + 4 * qCount ≤ shared.size ∧
    let qAll := shared.extract 777 (777 + 4 * qCount)
    let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
    let m := if idx = 2 then 9 else qCount - 9
    0 < m ∧
    leaves.size = 528 * m ∧
    let rt0 := shared.extract 0 32
    merklePrunedSpec rt0 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs ∧
    let a0 := roleT0Alpha shared 0
    let a1 := roleT0Alpha shared 1
    let a2 := roleT0Alpha shared 2
    let a3 := roleT0Alpha shared 3
    let a4 := roleT0Alpha shared 4
    let a5 := roleT0Alpha shared 5
    a0.canonical ∧ a1.canonical ∧ a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
    let fp := inp0.unlockingBytecode.extract 4152 7224
    let aFinal := decodeEF3List fp 128
    (∀ c ∈ aFinal, c.canonical) ∧
    (∀ i : Nat, i < m →
      let q_i := readU32LE qShard (4 * i)
      let ybi_i := (W25_INV ^ q_i) % P
      let u_i := (W25_INV ^ (64 * q_i)) % P
      let leaf512_i := leaves.extract (528 * i) (528 * i + 512)
      (∀ j : Nat, j < 64 → FpCanon (readU64LE leaf512_i (8 * j))) ∧
      let folded_i := foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf512_i ybi_i
      let fe_i := finalEvalSpec aFinal u_i
      EF3.scale folded_i ((fe_i.2 * INV_64) % P) = fe_i.1)

end CashVM.MiniVmV3Spec
