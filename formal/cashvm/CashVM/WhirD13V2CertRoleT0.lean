import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertSmall
import CashVM.WhirD13V2CertEqMle
import CashVM.WhirD13V2CertFold
import CashVM.WhirD13V2CertFinalEval
import CashVM.WhirD13V2CertWhirCore

/-!
# CashVM.WhirD13V2CertRoleT0

Direct zero-`sorry` Lean 4 bytecode certification of `v2FnBody_62` (`ROLE_T0`, 300 B, 247 ops,
7 `OP_BEGIN..OP_UNTIL` loops, 2 `OP_IF..OP_ELSE..OP_ENDIF` branches) from shipped
`whir-m1-d13-v2/code/blob1.hex`:

- **Dual-shard Tree-0 verifier** executed by Input 2 (`idx = 2`, first 9 queries, pad target `4800 B`)
  and Input 3 (`idx = 3`, remaining `q - 9` queries, pad target `4352 B`).
- Verifies:
  1. Exact stack depth 3 (`[pad, sibs, leaves]`) and non-malleable zero-padding (`OP_NUM2BIN(0, target - |sibs|)`).
  2. Cross-input `READ_HEAD_SHARED` (`fn 86`) from Input 0 (`offset 6676`) and non-empty shard query split (`36 B` vs remainder).
  3. Leaf SHA-256 hashing (`528 B = 512 B leaf || 16 B salt`) + exact `leaves` drain + `MERKLE_PRUNED` (`fn 99`) against `rt0` at height `19`.
  4. `MK_POW` (`fn 97`) + `POW5` (`fn 98`) computing `ybi_i = W25_INV^{q_i} mod P` for every query in the shard.
  5. Pairing `(leaf512_i, ybi_i)` and unpacking `alphas0` (`144 B = 6 × EF3`) into 14 hoisted Kronecker items (`pack17 a0, pack17 a1`, `4 × colsk`).
  6. 6-level base-field WHIR folding via `FOLD_T0_BASE_K6` (`fn 102`) + `UNPK_SK` (`fn 4`).
  7. Cross-input `READ_HEAD_EVAL_SLICE` (`fn 70`, `a_final` `3072 B` at `offset 3260`) + `PACK_FP` (`fn 103`) +
     `FINAL_EVAL` (`fn 104`) + `MULF` (`fn 31`) verifying for every query `i < m` that
     `folded_i · (u_i^{127} · 64^{-1}) = evalPoly128EF3 aFinal u_i` where `u_i = W25_INV^{64 · q_i} mod P`.
  8. Complete stack drain + clean altStack + push `1`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

/-! ## Section 0: Mathematical Specification (`CashVM.WhirD13V2Spec`) -/

set_option maxRecDepth 2000

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-- Primitive `2^25`-th inverse root of unity `W25_INV = W25^{-1} mod P` for Tree-0 domain evaluation. -/
def W25_INV : Int := 13843946492009319323

/-- Multiplicative inverse `64^{-1} mod P` normalizing the unscaled 6-level WHIR fold. -/
def INV_64 : Int := 18158513693329981441

/-- All-zero byte array of exact length `n` (canonical non-malleable `OP_NUM2BIN(0, n)` pad). -/
def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (List.replicate n (0x00 : UInt8)).toArray

/-- Extract `k` Merkle leaf entries `(q_i, SHA256(leafRaw_i))` starting at query index `off`
    from `qShard` (`4 * m` bytes) and `leaves` (`528 * m` bytes: `512 B` leaf + `16 B` salt). -/
def roleT0MerkleLeaves (qShard leaves : ByteArray) : Nat → Nat → List (Nat × ByteArray)
  | _, 0 => []
  | off, k + 1 =>
    (readU32LE qShard (4 * off), Sha256.sha256 (leaves.extract (528 * off) (528 * (off + 1)))) ::
    roleT0MerkleLeaves qShard leaves (off + 1) k

/-- Extract the `j`-th `F_{p³}` folding challenge from `alphas0 = shared[32 .. 176)`. -/
def roleT0Alpha (shared : ByteArray) (j : Nat) : EF3 :=
  decodeEF3_24 (shared.extract (32 + 24 * j) (32 + 24 * (j + 1)))

/-- Exact CashVM step cost of `ROLE_T0` (`v2FnBody_62`). -/
def roleT0Cost (qShard leaves sibs : ByteArray) (m : Nat) : Nat :=
  5246 + 4111 * m + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs

/-- Transaction-indexed step cost of `ROLE_T0` (`v2FnBody_62`). -/
def roleT0CostOf (tx : Tx) (idx : Nat) (sibs leaves : ByteArray) : Nat :=
  match tx.inputs[0]? with
  | none => 0
  | some inp0 =>
    let shared := inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size
    let qCount := decodeNatLE (shared.extract 776 777).data.toList
    let qAll := shared.extract 777 (777 + 4 * qCount)
    let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
    let m := if idx = 2 then 9 else qCount - 9
    roleT0Cost qShard leaves sibs m

/-- **Complete mathematical specification of `ROLE_T0` (`v2FnBody_62`, Inputs 2 & 3):**
    Verifies dual-shard non-malleable zero-padding, Input-0 `shared` & `a_final` framing,
    height-19 pruned Merkle multiproof against `rt0`, canonical `alphas0`, `a_final`, and leaf lanes,
    and for EVERY query `i < m` in the shard, exact equality between the 6-level base-field WHIR
    leaf fold `foldT0BaseK6EF3` (scaled by `u_i^{127} · 64^{-1} mod P`) and
    `evalPoly128EF3 aFinal u_i` at `u_i = W25_INV^{64 · q_i} mod P`! -/
def RoleT0Valid (tx : Tx) (idx : Nat) (pad sibs leaves : ByteArray) : Prop :=
  idx < 2 ^ 31 ∧
  let padTarget := if idx = 2 then 4800 else 4352
  sibs.size ≤ padTarget ∧
  pad = zeroBytes (padTarget - sibs.size) ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    6679 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 6676 6677 = ByteArray.mk #[0x4d] ∧
    let len2 := inp0.unlockingBytecode.extract 6677 6679
    let shared := inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size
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
    let fp := inp0.unlockingBytecode.extract 3260 6332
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

theorem inv64_mul_64_mod_P : (INV_64 * 64) % P = 1 := by decide

private theorem w25Inv_mul_w25_mod_P : (W25_INV * 5456943929260765144) % P = 1 := by decide

private theorem pow_mul_int (a b : Int) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    rw [Int.mul_assoc (a ^ k) (b ^ k), ← Int.mul_assoc (b ^ k) a b,
        Int.mul_comm (b ^ k) a, Int.mul_assoc a (b ^ k) b, ← Int.mul_assoc (a ^ k) a]

private theorem pow_emod_int (a : Int) (n : Nat) : ((a % P) ^ n) % P = (a ^ n) % P := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

private theorem pow_pow_int (a : Int) (m n : Nat) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, ih, Nat.mul_succ]
    have hadd : ∀ p q : Nat, a ^ (p + q) = a ^ p * a ^ q := fun p q => by
      induction q with
      | zero => simp
      | succ r ihr => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ihr, Int.mul_assoc]
    exact (hadd (m * k) m).symm

private theorem one_pow_int (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih]; rfl

theorem w25Inv_pow_mod_pos (e : Nat) : 0 < (W25_INV ^ e) % P := by
  have hge : 0 ≤ (W25_INV ^ e) % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have hne : (W25_INV ^ e) % P ≠ 0 := by
    intro hz
    have h1 : (((W25_INV ^ e) % P) * (5456943929260765144 ^ e)) % P = 0 := by rw [hz]; simp
    have h2 : (((W25_INV ^ e) % P) * (5456943929260765144 ^ e)) % P = 1 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← pow_mul_int, ← pow_emod_int,
          w25Inv_mul_w25_mod_P, one_pow_int]
      decide
    omega
  omega

theorem w25Inv_pow64_eq (q : Nat) : (((W25_INV ^ q) % P) ^ 64) % P = (W25_INV ^ (64 * q)) % P := by
  rw [pow_emod_int, pow_pow_int, Nat.mul_comm]

end CashVM.WhirD13V2Spec

/-! ## Section 1: Chunked Bytecode Decoding & O(1) Indexing (`v2FnBody_62`) -/

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

private def v2FnOps_62_c0 : Array Opcode := #[
  .opDepth, .opSmallInt 3, .opNumEqualVerify, .push .op0 ByteArray.empty, .opInputIndex, .opSmallInt 2,
  .opNumEqual, .opIf, .push (.direct 2) (ByteArray.mk #[0xc0, 0x12]), .opElse, .push (.direct 2) (ByteArray.mk #[0x00, 0x11]), .opEndIf,
  .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin,
  .opEqualVerify
]
private def v2FnOps_62_c1 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opNip, .opSmallInt 1,
  .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .opSmallInt 2, .opLShiftNum,
  .opSplit, .opDrop, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf,
  .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop, .opElse, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit,
  .opNip, .opEndIf, .opSize, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify
]
private def v2FnOps_62_c2 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opSmallInt 2, .opPick, .opBegin,
  .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit,
  .opToAltStack, .opSha256, .opCat, .opCat, .opFromAltStack, .opFromAltStack,
  .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNip,
  .opNot, .opVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
  .opDrop, .push (.direct 1) (ByteArray.mk #[0x13]), .opRot, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x63]),
  .opInvoke
]
private def v2FnOps_62_c3 : Array Opcode := #[
  .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]),
  .opSplit, .opDrop, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00]),
  .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 5, .opPick, .opBegin,
  .opSmallInt 4, .opSplit, .opToAltStack, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x62]),
  .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot,
  .opUntil, .opDrop, .op2Drop, .op2Drop, .opDrop
]
private def v2FnOps_62_c4 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]),
  .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opDrop, .opFromAltStack,
  .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack,
  .opDrop
]
private def v2FnOps_62_c5 : Array Opcode := #[
  .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 5, .opInvoke,
  .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
  .opSwap, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opAdd,
  .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 5,
  .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opFromAltStack, .opSize, .opNot,
  .opUntil, .opDrop
]
private def v2FnOps_62_c6 : Array Opcode := #[
  .op1Negate, .opToAltStack, .opBegin, .opSmallInt 15, .opRoll, .opSmallInt 15,
  .opRoll, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .opToAltStack, .opSmallInt 4, .opInvoke,
  .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap,
  .opToAltStack, .opToAltStack, .opSmallInt 14, .opPick, .opSize, .opNip,
  .opNot, .opUntil, .op2Drop, .op2Drop, .op2Drop, .op2Drop,
  .op2Drop, .op2Drop, .op2Drop, .opDrop
]
private def v2FnOps_62_c7 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .opBegin, .opFromAltStack,
  .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6,
  .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00]), .opMul, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opMod,
  .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot,
  .opNumEqualVerify, .opNumEqualVerify, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan,
  .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opBegin,
  .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1
]

def v2FnOps_62 : Array Opcode :=
  v2FnOps_62_c0 ++ v2FnOps_62_c1 ++ v2FnOps_62_c2 ++ v2FnOps_62_c3 ++
  v2FnOps_62_c4 ++ v2FnOps_62_c5 ++ v2FnOps_62_c6 ++ v2FnOps_62_c7

private def fn62_b0 : List UInt8 := [0x74, 0x53, 0x9d, 0x00, 0xc0, 0x52, 0x9c, 0x63, 0x02, 0xc0, 0x12, 0x67, 0x02, 0x00, 0x11, 0x68, 0x53, 0x79, 0x82, 0x77, 0x94, 0x80, 0x88]
private def fn62_b1 : List UInt8 := [0x01, 0x56, 0x8a, 0x02, 0x08, 0x03, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x57, 0x8a, 0x52, 0x8d, 0x7f, 0x75, 0xc0, 0x52, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x75, 0x67, 0x01, 0x24, 0x7f, 0x77, 0x68, 0x82, 0x00, 0xa0, 0x69]
private def fn62_b2 : List UInt8 := [0x00, 0x54, 0x79, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x7c, 0x02, 0x10, 0x02, 0x7f, 0x6b, 0xa8, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x01, 0x20, 0x7f, 0x75, 0x01, 0x13, 0x7b, 0x55, 0x79, 0x01, 0x63, 0x8a]
private def fn62_b3 : List UInt8 := [0x51, 0x79, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x4f, 0x6b, 0x09, 0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00, 0x55, 0x01, 0x61, 0x8a, 0x55, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x57, 0x8a, 0x01, 0x62, 0x8a, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d, 0x75]
private def fn62_b4 : List UInt8 := [0x00, 0x54, 0x79, 0x65, 0x82, 0x02, 0x10, 0x02, 0x94, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x75]
private def fn62_b5 : List UInt8 := [0x6c, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x01, 0x2f, 0x8a, 0x93, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x01, 0x2f, 0x8a, 0x93, 0x7c, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x55, 0x8a, 0x01, 0x17, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75]
private def fn62_b6 : List UInt8 := [0x4f, 0x6b, 0x65, 0x5f, 0x7a, 0x5f, 0x7a, 0x01, 0x66, 0x8a, 0x6b, 0x54, 0x8a, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x6b, 0x5e, 0x79, 0x82, 0x77, 0x91, 0x66, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x75]
private def fn62_b7 : List UInt8 := [0x01, 0x46, 0x8a, 0x01, 0x67, 0x8a, 0x65, 0x6c, 0x01, 0x68, 0x8a, 0x6c, 0x6c, 0x6c, 0x56, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00, 0x95, 0x01, 0x16, 0x8a, 0x97, 0x01, 0x1f, 0x8a, 0x53, 0x7a, 0x9d, 0x7b, 0x9d, 0x9d, 0x6c, 0x76, 0x00, 0x9f, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]

private def fn62_bChunks : List (List UInt8) :=
  [fn62_b0, fn62_b1, fn62_b2, fn62_b3, fn62_b4, fn62_b5, fn62_b6, fn62_b7]

private def fn62_oChunks : List (Array Opcode) :=
  [v2FnOps_62_c0, v2FnOps_62_c1, v2FnOps_62_c2, v2FnOps_62_c3,
   v2FnOps_62_c4, v2FnOps_62_c5, v2FnOps_62_c6, v2FnOps_62_c7]

set_option maxRecDepth 20000 in
theorem decode_v2FnBody_62 : decodeBytecode v2FnBody_62 = some v2FnOps_62 := by
  apply decode_of_chunks_eq v2FnBody_62 v2FnOps_62 fn62_bChunks fn62_oChunks
  · rfl
  · simp only [v2FnOps_62, fn62_oChunks, Array.toList_append,
               List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
               List.append_nil, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    intro i h1 h2
    have hi : i < 8 := h1
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro o ho
    simp only [fn62_oChunks, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_62 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3e]) = some v2FnBody_62 := rfl

private theorem v2FnLookup_70' : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x46]) = some v2FnBody_70 := rfl
private theorem v2FnLookup_86' : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x56]) = some v2FnBody_86 := rfl

private def SliceAt62 (ops sub : Array Opcode) (base : Nat) : Prop :=
  ∃ hle : base + sub.size ≤ ops.size,
    ∀ (i : Nat) (hi : i < sub.size), ops[base + i]'(by omega) = sub[i]'hi

private theorem SliceAt62.self (ops : Array Opcode) : SliceAt62 ops ops 0 :=
  ⟨by omega, fun i hi => by simp⟩

private theorem SliceAt62.left {ops a b : Array Opcode} {base : Nat}
    (h : SliceAt62 ops (a ++ b) base) : SliceAt62 ops a base := by
  rcases h with ⟨hle, hget⟩
  refine ⟨by rw [Array.size_append] at hle; omega, fun i hi => ?_⟩
  have h1 := hget i (by rw [Array.size_append]; omega)
  rw [Array.getElem_append_left hi] at h1
  exact h1

private theorem SliceAt62.right {ops a b : Array Opcode} {base : Nat}
    (h : SliceAt62 ops (a ++ b) base) : SliceAt62 ops b (base + a.size) := by
  rcases h with ⟨hle, hget⟩
  refine ⟨by rw [Array.size_append] at hle; omega, fun i hi => ?_⟩
  have h1 := hget (a.size + i) (by rw [Array.size_append]; omega)
  rw [Array.getElem_append_right (by omega)] at h1
  simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h1

private theorem c0_sz62 : v2FnOps_62_c0.size = 19 := rfl
private theorem c1_sz62 : v2FnOps_62_c1.size = 30 := rfl
private theorem c2_sz62 : v2FnOps_62_c2.size = 37 := rfl
private theorem c3_sz62 : v2FnOps_62_c3.size = 35 := rfl
private theorem c4_sz62 : v2FnOps_62_c4.size = 19 := rfl
private theorem c5_sz62 : v2FnOps_62_c5.size = 32 := rfl
private theorem c6_sz62 : v2FnOps_62_c6.size = 34 := rfl
private theorem c7_sz62 : v2FnOps_62_c7.size = 41 := rfl

private theorem v2FnOps_62_size : v2FnOps_62.size = 247 := by
  unfold v2FnOps_62
  simp only [Array.size_append, c0_sz62, c1_sz62, c2_sz62, c3_sz62, c4_sz62, c5_sz62, c6_sz62, c7_sz62]

private theorem ip62 (k : Nat) (hk : k < 247) : k < v2FnOps_62.size := by
  rw [v2FnOps_62_size]; exact hk

private theorem fn62_slices :
    SliceAt62 v2FnOps_62 v2FnOps_62_c0 0 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c1 19 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c2 49 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c3 86 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c4 121 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c5 140 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c6 172 ∧
    SliceAt62 v2FnOps_62 v2FnOps_62_c7 206 := by
  have hall : SliceAt62 v2FnOps_62 v2FnOps_62 0 := SliceAt62.self v2FnOps_62
  unfold v2FnOps_62 at hall
  have s7 : SliceAt62 v2FnOps_62 v2FnOps_62_c7 206 := by
    have h := hall.right
    simp only [Array.size_append, c0_sz62, c1_sz62, c2_sz62, c3_sz62, c4_sz62, c5_sz62, c6_sz62] at h
    exact h
  have h6 := hall.left
  have s6 : SliceAt62 v2FnOps_62 v2FnOps_62_c6 172 := by
    have h := h6.right
    simp only [Array.size_append, c0_sz62, c1_sz62, c2_sz62, c3_sz62, c4_sz62, c5_sz62] at h
    exact h
  have h5 := h6.left
  have s5 : SliceAt62 v2FnOps_62 v2FnOps_62_c5 140 := by
    have h := h5.right
    simp only [Array.size_append, c0_sz62, c1_sz62, c2_sz62, c3_sz62, c4_sz62] at h
    exact h
  have h4 := h5.left
  have s4 : SliceAt62 v2FnOps_62 v2FnOps_62_c4 121 := by
    have h := h4.right
    simp only [Array.size_append, c0_sz62, c1_sz62, c2_sz62, c3_sz62] at h
    exact h
  have h3 := h4.left
  have s3 : SliceAt62 v2FnOps_62 v2FnOps_62_c3 86 := by
    have h := h3.right
    simp only [Array.size_append, c0_sz62, c1_sz62, c2_sz62] at h
    exact h
  have h2 := h3.left
  have s2 : SliceAt62 v2FnOps_62 v2FnOps_62_c2 49 := by
    have h := h2.right
    simp only [Array.size_append, c0_sz62, c1_sz62] at h
    exact h
  have h1 := h2.left
  have s1 : SliceAt62 v2FnOps_62 v2FnOps_62_c1 19 := by
    have h := h1.right
    simp only [c0_sz62] at h
    exact h
  have s0 : SliceAt62 v2FnOps_62 v2FnOps_62_c0 0 := h1.left
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

private theorem op62_c0 (i : Nat) (hi : i < 19) : v2FnOps_62[i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c0[i]'hi := by
  rcases fn62_slices.1 with ⟨_, h⟩
  simpa using h i hi

private theorem op62_c1 (i : Nat) (hi : i < 30) : v2FnOps_62[19 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c1[i]'hi := by
  rcases fn62_slices.2.1 with ⟨_, h⟩
  exact h i hi

private theorem op62_c2 (i : Nat) (hi : i < 37) : v2FnOps_62[49 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c2[i]'hi := by
  rcases fn62_slices.2.2.1 with ⟨_, h⟩
  exact h i hi

private theorem op62_c3 (i : Nat) (hi : i < 35) : v2FnOps_62[86 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c3[i]'hi := by
  rcases fn62_slices.2.2.2.1 with ⟨_, h⟩
  exact h i hi

private theorem op62_c4 (i : Nat) (hi : i < 19) : v2FnOps_62[121 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c4[i]'hi := by
  rcases fn62_slices.2.2.2.2.1 with ⟨_, h⟩
  exact h i hi

private theorem op62_c5 (i : Nat) (hi : i < 32) : v2FnOps_62[140 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c5[i]'hi := by
  rcases fn62_slices.2.2.2.2.2.1 with ⟨_, h⟩
  exact h i hi

private theorem op62_c6 (i : Nat) (hi : i < 34) : v2FnOps_62[172 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c6[i]'hi := by
  rcases fn62_slices.2.2.2.2.2.2.1 with ⟨_, h⟩
  exact h i hi

private theorem op62_c7 (i : Nat) (hi : i < 41) : v2FnOps_62[206 + i]'(by rw [v2FnOps_62_size]; omega) = v2FnOps_62_c7[i]'hi := by
  rcases fn62_slices.2.2.2.2.2.2.2 with ⟨_, h⟩
  exact h i hi

/-! ## Section 2: Shared Constants, Padding, Power-Table & Stack Helpers -/

private theorem enc_4800 : encodeScriptNum (Int.ofNat 4800) = ByteArray.mk #[0xc0, 0x12] :=
  encodeScriptNum_of_pos_bytes 4800 [0xc0, 0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_4352 : encodeScriptNum (Int.ofNat 4352) = ByteArray.mk #[0x00, 0x11] :=
  encodeScriptNum_of_pos_bytes 4352 [0x00, 0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_776 : encodeScriptNum (Int.ofNat 776) = ByteArray.mk #[0x08, 0x03] :=
  encodeScriptNum_of_pos_bytes 776 [0x08, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_36 : encodeScriptNum (Int.ofNat 36) = ByteArray.mk #[0x24] :=
  encodeScriptNum_of_pos_bytes 36 [0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_528 : encodeScriptNum (Int.ofNat 528) = ByteArray.mk #[0x10, 0x02] :=
  encodeScriptNum_of_pos_bytes 528 [0x10, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_512 : encodeScriptNum (Int.ofNat 512) = ByteArray.mk #[0x00, 0x02] :=
  encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_19 : encodeScriptNum (Int.ofNat 19) = ByteArray.mk #[0x13] :=
  encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_144 : encodeScriptNum (Int.ofNat 144) = ByteArray.mk #[0x90, 0x00] :=
  encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_w25Inv :
    encodeScriptNum W25_INV = ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00] :=
  encodeScriptNum_of_pos_bytes 13843946492009319323 [0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_inv64 :
    encodeScriptNum INV_64 = ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00] :=
  encodeScriptNum_of_pos_bytes 18158513693329981441 [0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem enc_neg1 : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  apply ba_ext
  unfold encodeScriptNum encodeScriptNumBytes
  change (attachSign true (encodeNatLE 1)).toArray = #[0x81]
  have h1 : encodeNatLE 1 = [1] := by rw [encodeNatLE]; simp; rw [encodeNatLE]; rfl
  rw [h1]; decide

private theorem encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem padScriptNum_zero (n : Nat) :
    padScriptNum (encodeScriptNum 0) n = some (zeroBytes n) := by
  unfold padScriptNum padScriptNumBytes zeroBytes
  have h0 : (encodeScriptNum 0).data.toList = [] := rfl
  rw [h0]
  cases n with
  | zero => rfl
  | succ k =>
    simp only [List.length_nil, gt_iff_lt, Nat.not_lt_zero, ↓reduceIte, beq_iff_eq,
               Nat.zero_ne_add_one, splitSign, Nat.sub_zero, Nat.add_sub_cancel,
               List.nil_append, Option.map_some, Bool.false_eq_true]
    congr 1
    apply ba_ext
    apply Array.toList_inj.mp
    simp only [List.toList_toArray, List.replicate_succ']

private theorem ba_size_append' (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem ba_append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext
  simp only [ba_data_append, Array.append_assoc]

private theorem ba_append_empty_left' (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext
  simp only [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  exact Array.empty_append

private theorem ba_append_empty_right' (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext
  simp only [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  exact Array.append_empty

private theorem encodeNatFixed_decodeNatLE_list : ∀ (n : Nat) (l : List UInt8),
    l.length = n → encodeNatFixed n (decodeNatLE l) = l
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    unfold encodeNatFixed decodeNatLE
    have hblt : b.toNat < 256 := b.toBitVec.isLt
    have hmod : (b.toNat + 256 * decodeNatLE bs) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hblt]
    have hdiv : (b.toNat + 256 * decodeNatLE bs) / 256 = decodeNatLE bs := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hblt, Nat.zero_add]
    rw [hdiv]
    congr 1
    · rw [hmod]; exact UInt8.ofNat_toNat
    · exact encodeNatFixed_decodeNatLE_list k bs h

private theorem encodeNatFixed_decodeNatLE_ba (n : Nat) (bs : ByteArray) (h : bs.size = n) :
    ByteArray.mk (encodeNatFixed n (decodeNatLE bs.data.toList)).toArray = bs := by
  apply ba_ext
  apply Array.toList_inj.mp
  simp only [List.toList_toArray]
  exact encodeNatFixed_decodeNatLE_list n bs.data.toList h

private theorem decodeScriptNum_encodeNatFixed_9 (x : Int) (hx : FpCanon x) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) = x := by
  have hlt : x.toNat < 256 ^ 8 := by
    have h1 := fpCanon_toNat_lt hx
    have h2 : PNat < 256 ^ 8 := by decide
    omega
  unfold decodeScriptNum
  simp only [List.toList_toArray]
  rw [decodeScriptNumBytes_encodeNatFixed 8 x.toNat (by omega)]
  exact ofNat_toNat_eq hx.1

private theorem ba_extract_append_left_exact (a b : ByteArray) (s e : Nat) (hse : s ≤ e) (hle : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ba_ext
  rw [ba_data_extract (a ++ b) s e hse, ba_data_extract a s e hse]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  rw [List.drop_append_of_le_length (by change s ≤ a.size; omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; change e - s ≤ a.size - s; omega)]

private theorem ba_extract_append_right_exact (a b : ByteArray) (s e : Nat)
    (hs : a.size ≤ s) (hse : s ≤ e) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ba_ext
  rw [ba_data_extract (a ++ b) s e hse, ba_data_extract b (s - a.size) (e - a.size) (by omega)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hs' : s = a.data.toList.length + (s - a.size) := by change s = a.size + (s - a.size); omega
  have hsub : e - s = (e - a.size) - (s - a.size) := by omega
  rw [hsub, List.drop_append, List.drop_eq_nil_of_le (by change a.data.toList.length ≤ s; exact hs), List.nil_append]
  rfl

private theorem ba_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ba_ext
  rw [ba_data_extract a 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_refl _)

private theorem mkPowIter_step_props (m : Nat) (base : Int) (stride start : Nat) (tbl : ByteArray)
    (hsz : tbl.size = 9 * start)
    (hprev : ∀ j : Nat, j < start →
      decodeScriptNum (tbl.extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P) :
    let res := mkPowIter m ((base ^ (start * stride)) % P) ((base ^ stride) % P) tbl
    res.1 = (base ^ ((start + m) * stride)) % P ∧
    res.2.size = 9 * (start + m) ∧
    (∀ j : Nat, j < start + m →
      decodeScriptNum (res.2.extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P) := by
  induction m generalizing start tbl with
  | zero =>
    exact ⟨by simp [mkPowIter], by simpa [mkPowIter] using hsz, by simpa [mkPowIter] using hprev⟩
  | succ k ih =>
    simp only [mkPowIter, mkPowStep]
    have hvalC : FpCanon ((base ^ (start * stride)) % P) :=
      ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hnext : (((base ^ (start * stride)) % P) * ((base ^ stride) % P)) % P =
        (base ^ ((start + 1) * stride)) % P := by
      rw [← Int.mul_emod]
      have hpowAdd : ∀ p q : Nat, base ^ (p + q) = base ^ p * base ^ q := fun p q => by
        induction q with
        | zero => simp
        | succ r ihr => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ihr, Int.mul_assoc]
      rw [← hpowAdd, ← Nat.succ_mul]
    rw [hnext]
    let entry := ByteArray.mk (encodeNatFixed 9 ((base ^ (start * stride)) % P).toNat).toArray
    have hentSz : entry.size = 9 := by
      change (encodeNatFixed 9 _).toArray.size = 9
      rw [List.size_toArray]; exact encodeNatFixed_length 9 _
    have hsz' : (tbl ++ entry).size = 9 * (start + 1) := by
      rw [ba_size_append', hsz, hentSz]; omega
    have hprev' : ∀ j : Nat, j < start + 1 →
        decodeScriptNum ((tbl ++ entry).extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P := by
      intro j hj
      by_cases hlt : j < start
      · rw [ba_extract_append_left_exact tbl entry (9 * j) (9 * j + 9) (by omega) (by omega)]
        exact hprev j hlt
      · have hjeq : j = start := by omega
        rw [hjeq]
        rw [ba_extract_append_right_exact tbl entry (9 * start) (9 * start + 9) (by omega) (by omega)]
        simp only [hsz, Nat.sub_self, show 9 * start + 9 - 9 * start = 9 by omega]
        have hexFull : entry.extract 0 9 = entry := by
          apply ba_ext
          rw [ba_data_extract entry 0 9 (by decide)]
          apply Array.toList_inj.mp
          simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
          exact List.take_of_length_le (by change entry.size ≤ 9; omega)
        rw [hexFull]
        exact decodeScriptNum_encodeNatFixed_9 _ hvalC
    have hrec := ih (start + 1) (tbl ++ entry) hsz' hprev'
    have hadd : start + 1 + k = start + (k + 1) := by omega
    rw [hadd] at hrec
    exact hrec

private theorem mkPowWindow_isPowTable16 (base : Int) (stride : Nat) :
    let w := mkPowWindow ((base ^ stride) % P)
    w.1 = (base ^ (16 * stride)) % P ∧
    IsPowTable16 w.2 (fun j => (base ^ (j * stride)) % P) := by
  unfold mkPowWindow
  let e0 := ByteArray.mk (encodeNatFixed 9 1).toArray
  have he0Sz : e0.size = 9 := by decide
  have h1mod : (base ^ (0 * stride)) % P = 1 := by simp; decide
  have hprev0 : ∀ j : Nat, j < 1 →
      decodeScriptNum (e0.extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [h1mod]
    decide
  have h1s : (base ^ (1 * stride)) % P = (base ^ stride) % P := by simp
  have h := mkPowIter_step_props 15 base stride 1 e0 he0Sz hprev0
  rw [h1s] at h
  dsimp only at h
  refine ⟨h.1, h.2.1, fun k hk => ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩, h.2.2 k hk⟩⟩

private theorem mkPowTablesSpec_5_isPowTable16 (base : Int) (hbase : FpCanon base) :
    ∃ t4 t3 t2 t1 t0 : ByteArray,
      mkPowTablesSpec 5 base = [t4, t3, t2, t1, t0] ∧
      IsPowTable16 t4 (fun k => (base ^ (k * 2 ^ 16)) % P) ∧
      IsPowTable16 t3 (fun k => (base ^ (k * 2 ^ 12)) % P) ∧
      IsPowTable16 t2 (fun k => (base ^ (k * 2 ^ 8)) % P) ∧
      IsPowTable16 t1 (fun k => (base ^ (k * 2 ^ 4)) % P) ∧
      IsPowTable16 t0 (fun k => (base ^ k) % P) := by
  have hb1 : base = (base ^ 1) % P := by
    have hp1 : base ^ 1 = base := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hp1]; exact (Int.emod_eq_of_lt hbase.1 hbase.2).symm
  have hw0 := mkPowWindow_isPowTable16 base 1
  have hw1 := mkPowWindow_isPowTable16 base 16
  have hw2 := mkPowWindow_isPowTable16 base 256
  have hw3 := mkPowWindow_isPowTable16 base 4096
  have hw4 := mkPowWindow_isPowTable16 base 65536
  dsimp only at hw0 hw1 hw2 hw3 hw4
  refine ⟨(mkPowWindow ((base ^ 65536) % P)).2,
          (mkPowWindow ((base ^ 4096) % P)).2,
          (mkPowWindow ((base ^ 256) % P)).2,
          (mkPowWindow ((base ^ 16) % P)).2,
          (mkPowWindow ((base ^ 1) % P)).2,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mkPowTablesSpec
    conv => lhs; rw [hb1]
    simp only [mkPowTablesAux, hw0.1, hw1.1, hw2.1, hw3.1,
               show 16 * 1 = 16 by decide, show 16 * 16 = 256 by decide,
               show 16 * 256 = 4096 by decide, show 16 * 4096 = 65536 by decide]
  · simpa [show (2 : Nat) ^ 16 = 65536 by decide] using hw4.2
  · simpa [show (2 : Nat) ^ 12 = 4096 by decide] using hw3.2
  · simpa [show (2 : Nat) ^ 8 = 256 by decide] using hw2.2
  · simpa [show (2 : Nat) ^ 4 = 16 by decide] using hw1.2
  · simpa [Nat.mul_one] using hw0.2

private theorem encodeScriptNum_pos_size_ne_zero (x : Int) (hx : 0 < x) :
    (encodeScriptNum x).data.size ≠ 0 := by
  intro h0
  have htb : toBool (encodeScriptNum x) = true := (toBool_encode_iff x).mpr (by omega)
  have hempty : (encodeScriptNum x).data.toList = [] := by
    cases h : (encodeScriptNum x).data.toList with
    | nil => rfl
    | cons _ _ =>
      have : (encodeScriptNum x).data.size = (encodeScriptNum x).data.toList.length := rfl
      rw [h0, h] at this; cases this
  unfold toBool at htb
  rw [hempty] at htb
  simp [toBoolBytes] at htb

private theorem pack17_eq_horner (a : EF3) :
    a.c0 + (a.c1 + a.c2 * B136) * B136 = pack17 a := by
  unfold pack17
  have hB : B272 = B136 * B136 := by decide
  rw [hB, Int.add_mul, Int.mul_assoc, Int.add_assoc]

private theorem fitsNum_mul_canon (x y : Int) (hx : FpCanon x) (hy : FpCanon y) :
    FitsNum (x * y) :=
  fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg hx.1 hy.1)
    (by
      have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by have := hx.2; omega) hy.1
      have h2 : (P - 1) * y ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by have := hy.2; omega) (by decide)
      have h3 : (P - 1) * (P - 1) < P * P := by decide
      omega) (by decide)

private theorem fpCanon_of_emod (x : Int) : FpCanon (x % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem ef3_scale_canonical (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨fpCanon_of_emod _, fpCanon_of_emod _, fpCanon_of_emod _⟩

private theorem list_getElem_append_right_exact {α : Type} (l1 : List α) (_l2 : List α) (h : l1.length = 14)
    (x : α) (r : List α) :
    (l1 ++ (x :: r))[14]? = some x := by
  rw [List.getElem?_append_right (by omega), h, Nat.sub_self]; rfl

private theorem removeAt_append_right {α : Type} : ∀ (n : Nat) (l1 l2 : List α) (k : Nat)
    (x : α) (r2 : List α),
    l1.length = n → removeAt k l2 = some (x, r2) →
    removeAt (n + k) (l1 ++ l2) = some (x, l1 ++ r2)
  | 0, [], l2, k, x, r2, _, hrm => by simpa using hrm
  | 0, _ :: _, _, _, _, _, h, _ => by simp at h
  | m + 1, [], _, _, _, _, h, _ => by simp at h
  | m + 1, a :: as, l2, k, x, r2, h, hrm => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hadd : m + 1 + k = (m + k) + 1 := by omega
    rw [hadd]
    simp only [List.cons_append, removeAt]
    rw [removeAt_append_right m as l2 k x r2 h hrm]

/-! ## Section 3: Phase 1 (Zero-Pad Verification) & Phase 2 (`READ_HEAD_SHARED` + Shard Split) -/

private theorem fn62_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (pad sibs leaves : ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hidx : idx < 2 ^ 31)
    (hsibLe : sibs.size ≤ if idx = 2 then 4800 else 4352)
    (hpad : pad = zeroBytes ((if idx = 2 then 4800 else 4352) - sibs.size)) :
    RunsTo 19
      { ops := v2FnOps_62, ip := 0, codeSep := cs,
        stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let target : Nat := if idx = 2 then 4800 else 4352
  have hPre : RunsTo 7
      { ops := v2FnOps_62, ip := 0, codeSep := cs,
        stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_depth hact (ip62 0 (by decide)) (by rw [op62_c0 0 (by decide)]; rfl)
    apply rt_smallInt 3 hact (ip62 1 (by decide)) (by rw [op62_c0 1 (by decide)]; rfl)
    apply rt_numEqVerify hcfg hact (ip62 2 (by decide)) (by rw [op62_c0 2 (by decide)]; rfl)
      (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (ip62 3 (by decide)) (by rw [op62_c0 3 (by decide)]; rfl) (by decide) (by decide)
    apply rt_inputIndex hact (ip62 4 (by decide)) (by rw [op62_c0 4 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip62 5 (by decide)) (by rw [op62_c0 5 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip62 6 (by decide)) (by rw [op62_c0 6 (by decide)]; rfl)
      (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide))
    exact runsTo_refl _
  have hBranch : RunsTo 5
      { ops := v2FnOps_62, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases h2 : idx = 2
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = true := by simp [h2]
      have ht : target = 4800 := by simp [target, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := v2FnOps_62, ip := 7, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (ip62 7 (by decide)) (by rw [op62_c0 7 (by decide)]; rfl) rfl
      have h8 := step1_push
        { ops := v2FnOps_62, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0xc0, 0x12]) rfl hcfg hactT (ip62 8 (by decide)) (by rw [op62_c0 8 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_4800] at h8
      have h9 := runsTo_else
        { ops := v2FnOps_62, ip := 9, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip62 9 (by decide)) (by rw [op62_c0 9 (by decide)]; rfl) rfl
      have h10 := runsTo_skip_inactive
        { ops := v2FnOps_62, ip := 10, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive]) (by dsimp only; rw [v2FnOps_62_size]; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [op62_c0 10 (by decide)]; rfl | succ _ => omega)
      have h11 := runsTo_endif
        { ops := v2FnOps_62, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip62 11 (by decide)) (by rw [op62_c0 11 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2 (Int.ofNat.inj h))
      have ht : target = 4352 := by simp [target, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := v2FnOps_62, ip := 7, codeSep := cs,
          stack := encodeBool false :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (ip62 7 (by decide)) (by rw [op62_c0 7 (by decide)]; rfl) rfl
      have h8 := runsTo_skip_inactive
        { ops := v2FnOps_62, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive]) (by dsimp only; rw [v2FnOps_62_size]; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [op62_c0 8 (by decide)]; rfl | succ _ => omega)
      have h9 := runsTo_else
        { ops := v2FnOps_62, ip := 9, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip62 9 (by decide)) (by rw [op62_c0 9 (by decide)]; rfl) rfl
      have h10 := step1_push
        { ops := v2FnOps_62, ip := 10, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0x00, 0x11]) rfl hcfg hactT (ip62 10 (by decide)) (by rw [op62_c0 10 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_4352] at h10
      have h11 := runsTo_endif
        { ops := v2FnOps_62, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4352) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip62 11 (by decide)) (by rw [op62_c0 11 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
  have htLe : target ≤ 4800 := by dsimp [target]; split <;> omega
  have hsibLe' : sibs.size ≤ target := hsibLe
  have hsubEq : Int.ofNat target - Int.ofNat sibs.data.size = Int.ofNat (target - sibs.size) := by
    change Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size)
    simp only [Int.ofNat_eq_natCast]; omega
  have hPost : RunsTo 7
      { ops := v2FnOps_62, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_smallInt 3 hact (ip62 12 (by decide)) (by rw [op62_c0 12 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 13 (by decide)) (by rw [op62_c0 13 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (ip62 14 (by decide)) (by rw [op62_c0 14 (by decide)]; rfl)
    apply rt_nip hact (ip62 15 (by decide)) (by rw [op62_c0 15 (by decide)]; rfl)
    apply rt_sub hcfg hact (ip62 16 (by decide)) (by rw [op62_c0 16 (by decide)]; rfl)
      (fitsNum_small target (by omega)) (fitsNum_small sibs.data.size (by change sibs.size < _; omega))
      (by rw [hsubEq]; exact fitsNum_small (target - sibs.size) (by omega))
    rw [hsubEq]
    have he0 : ByteArray.empty = encodeScriptNum 0 := rfl
    rw [he0]
    apply rt_num2bin hcfg hact (ip62 17 (by decide)) (by rw [op62_c0 17 (by decide)]; rfl)
      (fitsNum_small (target - sibs.size) (by omega)) (by omega)
      (fitsNum_small 0 (by decide)) (padScriptNum_zero (target - sibs.size))
    apply rt_eqVerify hact (ip62 18 (by decide)) (by rw [op62_c0 18 (by decide)]; rfl) hpad
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hBranch) hPost)

private theorem fn62_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (sibs leaves : ByteArray) (inp0 : TxInput)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hidx : idx < 2 ^ 31)
    (hin0 : tx.inputs[0]? = some inp0)
    (hge0 : 6679 ≤ inp0.unlockingBytecode.size) (hle0 : inp0.unlockingBytecode.size ≤ 10000)
    (htag : inp0.unlockingBytecode.extract 6676 6677 = ByteArray.mk #[0x4d])
    (hszEq : decodeNatLE (inp0.unlockingBytecode.extract 6677 6679).data.toList =
             (inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size).size)
    (hshGe : 777 ≤ (inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size).size)
    (hqGe : 9 ≤ decodeNatLE ((inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size).extract 776 777).data.toList)
    (hqFit : 777 + 4 * decodeNatLE ((inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size).extract 776 777).data.toList ≤
             (inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size).size)
    (hmPos : 0 < (if idx = 2 then 9 else decodeNatLE ((inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size).extract 776 777).data.toList - 9)) :
    let shared := inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size
    let qCount := decodeNatLE (shared.extract 776 777).data.toList
    let qAll := shared.extract 777 (777 + 4 * qCount)
    let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
    RunsTo 56
      { ops := v2FnOps_62, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 49, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let len2 := inp0.unlockingBytecode.extract 6677 6679
  let shared := inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size
  let qCountByte := shared.extract 776 777
  let qCount := decodeNatLE qCountByte.data.toList
  let qAll := shared.extract 777 (777 + 4 * qCount)
  let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
  have hshGe' : 777 ≤ shared.size := hshGe
  have hqGe' : 9 ≤ qCount := hqGe
  have hqFit' : 777 + 4 * qCount ≤ shared.size := hqFit
  have hmPos' : 0 < (if idx = 2 then 9 else qCount - 9) := hmPos
  have hlk86 := v2FnLookup_of_hasTable htbl v2FnLookup_86'
  have hlk7 := v2FnLookup_of_hasTable htbl v2FnLookup_7
  have hrem776Sz : (shared.extract 776 shared.size).size = shared.size - 776 := by
    rw [ba_size_extract shared 776 shared.size (Nat.le_trans (by decide : 776 ≤ 777) hshGe'), Nat.min_self]
  have hqByteEq : (shared.extract 776 shared.size).extract 0 1 = qCountByte :=
    ba_extract_extract shared 776 shared.size 0 1 (Nat.le_trans (by decide : 776 ≤ 777) hshGe') (Nat.le_sub_of_add_le' hshGe')
  have hqByteSz : qCountByte.size = 1 := by
    rw [ba_size_extract shared 776 777 (by decide), Nat.min_eq_left hshGe']
  have hqCountLt : qCount < 256 := by
    have h := decodeNatLE_lt_256_pow qCountByte.data.toList
    have hlen : qCountByte.data.toList.length = 1 := hqByteSz
    rw [hlen] at h; simpa using h
  have hafterEq : (shared.extract 776 shared.size).extract 1 (shared.extract 776 shared.size).size =
      shared.extract 777 shared.size := by
    rw [hrem776Sz]
    have h := ba_extract_extract shared 776 shared.size 1 (shared.size - 777)
      (Nat.le_trans (by decide : 776 ≤ 777) hshGe') (by omega)
    rw [show 776 + 1 = 777 by rfl, show 1 + (shared.size - 777) = shared.size - 776 by omega,
        show 777 + (shared.size - 777) = shared.size by omega] at h
    exact h
  have hafterSz : (shared.extract 777 shared.size).size = shared.size - 777 := by
    rw [ba_size_extract shared 777 shared.size hshGe', Nat.min_self]
  have hqAllEq : (shared.extract 777 shared.size).extract 0 (4 * qCount) = qAll := by
    have h := ba_extract_extract shared 777 shared.size 0 (4 * qCount) hshGe' ((Nat.zero_add _).symm ▸ Nat.le_sub_of_add_le' hqFit')
    rw [Nat.add_zero, Nat.zero_add] at h
    exact h
  have hqAllSz : qAll.size = 4 * qCount := by
    rw [ba_size_extract shared 777 (777 + 4 * qCount) (Nat.le_add_right 777 _), Nat.min_eq_left hqFit', Nat.add_sub_cancel_left]
  have hshl : Int.ofNat qCount * Int.ofNat (2 ^ 2) = Int.ofNat (4 * qCount) := by
    change Int.ofNat qCount * Int.ofNat 4 = Int.ofNat (4 * qCount)
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Nat.mul_comm]
  have hPre : RunsTo 43
      { ops := v2FnOps_62, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 36, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: qAll :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x56]) hcfg hact (ip62 19 (by decide)) (by rw [op62_c1 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn86_READ_HEAD_SHARED hact (ip62 20 (by decide)) (by rw [op62_c1 1 (by decide)]; rfl) hlk86 decode_v2FnBody_86
      ⟨hcfg, htbl, rfl, rfl, rfl, inp0, len2, shared, hin0, hle0, hge0, htag, rfl, rfl, hszEq, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x03]) hcfg hact (ip62 21 (by decide)) (by rw [op62_c1 2 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_776]
    apply rt_split hcfg hact (ip62 22 (by decide)) (by rw [op62_c1 3 (by decide)]; rfl) (fitsNum_small 776 (by decide)) (by omega)
    apply rt_nip hact (ip62 23 (by decide)) (by rw [op62_c1 4 (by decide)]; rfl)
    apply rt_smallInt 1 hact (ip62 24 (by decide)) (by rw [op62_c1 5 (by decide)]; rfl)
    apply rt_split hcfg hact (ip62 25 (by decide)) (by rw [op62_c1 6 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by rw [hrem776Sz]; omega)
    rw [hqByteEq, hafterEq]
    apply rt_swap hact (ip62 26 (by decide)) (by rw [op62_c1 7 (by decide)]; rfl)
    apply rt_smallInt 7 hact (ip62 27 (by decide)) (by rw [op62_c1 8 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact (ip62 28 (by decide)) (by rw [op62_c1 9 (by decide)]; rfl) hlk7 decode_v2FnBody_7
      ⟨hcfg, rfl, rfl, rfl, qCountByte, shared.extract 777 shared.size :: shared :: sibs :: leaves :: [], by omega, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip62 29 (by decide)) (by rw [op62_c1 10 (by decide)]; rfl)
    apply rt_lshift hcfg hact (ip62 30 (by decide)) (by rw [op62_c1 11 (by decide)]; rfl)
      (fitsNum_small qCount (by omega)) (fitsNum_small 2 (by decide)) (by decide)
      (by rw [hshl]; exact fitsNum_small (4 * qCount) (by omega))
    rw [hshl]
    apply rt_split hcfg hact (ip62 31 (by decide)) (by rw [op62_c1 12 (by decide)]; rfl)
      (fitsNum_small (4 * qCount) (by omega)) (by rw [hafterSz]; omega)
    rw [hqAllEq]
    apply rt_drop hact (ip62 32 (by decide)) (by rw [op62_c1 13 (by decide)]; rfl)
    apply rt_inputIndex hact (ip62 33 (by decide)) (by rw [op62_c1 14 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip62 34 (by decide)) (by rw [op62_c1 15 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip62 35 (by decide)) (by rw [op62_c1 16 (by decide)]; rfl)
      (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide))
    exact runsTo_refl _
  have hBranch : RunsTo 9
      { ops := v2FnOps_62, ip := 36, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: qAll :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 45, codeSep := cs,
        stack := qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases h2 : idx = 2
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = true := by simp [h2]
      have hqs : qShard = qAll.extract 0 36 := by simp [qShard, h2]
      rw [hcond, hqs]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h36 := runsTo_if_enter
        { ops := v2FnOps_62, ip := 36, codeSep := cs,
          stack := encodeBool true :: qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) (qAll :: shared :: sibs :: leaves :: [])
        rfl hact (ip62 36 (by decide)) (by rw [op62_c1 17 (by decide)]; rfl) rfl
      have hThen : RunsTo 3
          { ops := v2FnOps_62, ip := 37, codeSep := cs,
            stack := qAll :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_62, ip := 40, codeSep := cs,
            stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hactT (ip62 37 (by decide)) (by rw [op62_c1 18 (by decide)]; rfl) (by decide) (by decide)
        rw [← enc_36]
        apply rt_split hcfg hactT (ip62 38 (by decide)) (by rw [op62_c1 19 (by decide)]; rfl) (fitsNum_small 36 (by decide)) (by rw [hqAllSz]; omega)
        apply rt_drop hactT (ip62 39 (by decide)) (by rw [op62_c1 20 (by decide)]; rfl)
        exact runsTo_refl _
      have h40 := runsTo_else
        { ops := v2FnOps_62, ip := 40, codeSep := cs,
          stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip62 40 (by decide)) (by rw [op62_c1 21 (by decide)]; rfl) rfl
      have hSkip := runsTo_skip_inactive
        { ops := v2FnOps_62, ip := 41, codeSep := cs,
          stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 rfl (by simp [executionIsActive]) (by dsimp only; rw [v2FnOps_62_size]; omega)
        (fun k hk => by
          have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hc with rfl | rfl | rfl <;> dsimp only
          · rw [op62_c1 22 (by decide)]; rfl
          · rw [op62_c1 23 (by decide)]; rfl
          · rw [op62_c1 24 (by decide)]; rfl)
      have h44 := runsTo_endif
        { ops := v2FnOps_62, ip := 44, codeSep := cs,
          stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip62 44 (by decide)) (by rw [op62_c1 25 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h36 hThen) h40) hSkip) h44)
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2 (Int.ofNat.inj h))
      have hqs : qShard = qAll.extract 36 (4 * qCount) := by simp [qShard, h2]
      rw [hcond, hqs]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h36 := runsTo_if_enter
        { ops := v2FnOps_62, ip := 36, codeSep := cs,
          stack := encodeBool false :: qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) (qAll :: shared :: sibs :: leaves :: [])
        rfl hact (ip62 36 (by decide)) (by rw [op62_c1 17 (by decide)]; rfl) rfl
      have hSkip := runsTo_skip_inactive
        { ops := v2FnOps_62, ip := 37, codeSep := cs,
          stack := qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 rfl (by simp [executionIsActive]) (by dsimp only; rw [v2FnOps_62_size]; omega)
        (fun k hk => by
          have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hc with rfl | rfl | rfl <;> dsimp only
          · rw [op62_c1 18 (by decide)]; rfl
          · rw [op62_c1 19 (by decide)]; rfl
          · rw [op62_c1 20 (by decide)]; rfl)
      have h40 := runsTo_else
        { ops := v2FnOps_62, ip := 40, codeSep := cs,
          stack := qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip62 40 (by decide)) (by rw [op62_c1 21 (by decide)]; rfl) rfl
      have hElse : RunsTo 3
          { ops := v2FnOps_62, ip := 41, codeSep := cs,
            stack := qAll :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_62, ip := 44, codeSep := cs,
            stack := qAll.extract 36 (4 * qCount) :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hactT (ip62 41 (by decide)) (by rw [op62_c1 22 (by decide)]; rfl) (by decide) (by decide)
        rw [← enc_36]
        apply rt_split hcfg hactT (ip62 42 (by decide)) (by rw [op62_c1 23 (by decide)]; rfl) (fitsNum_small 36 (by decide)) (by rw [hqAllSz]; omega)
        rw [hqAllSz]
        apply rt_nip hactT (ip62 43 (by decide)) (by rw [op62_c1 24 (by decide)]; rfl)
        exact runsTo_refl _
      have h44 := runsTo_endif
        { ops := v2FnOps_62, ip := 44, codeSep := cs,
          stack := qAll.extract 36 (4 * qCount) :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip62 44 (by decide)) (by rw [op62_c1 25 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h36 hSkip) h40) hElse) h44)
  have hqsSz : qShard.size = 4 * (if idx = 2 then 9 else qCount - 9) := by
    by_cases h2 : idx = 2
    · have hqS : qShard = qAll.extract 0 36 := by simp [qShard, h2]
      simp only [h2, ↓reduceIte]
      rw [hqS, ba_size_extract qAll 0 36 (by decide), Nat.min_eq_left (by rw [hqAllSz]; exact Nat.mul_le_mul_left 4 hqGe')]
    · have hqS : qShard = qAll.extract 36 (4 * qCount) := by simp [qShard, h2]
      simp only [h2, ↓reduceIte]
      rw [hqS, ba_size_extract qAll 36 (4 * qCount) (Nat.mul_le_mul_left 4 hqGe'), Nat.min_eq_left (by rw [hqAllSz]; exact Nat.le_refl _), Nat.mul_sub_left_distrib]
  have hqsPos : (0 : Int) < Int.ofNat qShard.data.size := by
    have hpos : 0 < qShard.size := by rw [hqsSz]; exact Nat.mul_pos (by decide) hmPos'
    exact Int.natCast_pos.mpr hpos
  have hqsLt : qShard.data.size < 2000 := by
    change qShard.size < 2000; rw [hqsSz]; split <;> omega
  have hPost : RunsTo 4
      { ops := v2FnOps_62, ip := 45, codeSep := cs,
        stack := qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 49, codeSep := cs,
        stack := qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_size hact (ip62 45 (by decide)) (by rw [op62_c1 26 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip62 46 (by decide)) (by rw [op62_c1 27 (by decide)]; rfl) (by decide) (by decide)
    change RunsTo _ { ops := v2FnOps_62, ip := 47, codeSep := cs,
                      stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat qShard.data.size) :: qShard :: shared :: sibs :: leaves :: [],
                      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    apply rt_gt hcfg hact (ip62 47 (by decide)) (by rw [op62_c1 28 (by decide)]; rfl)
      (fitsNum_small qShard.data.size (by omega)) (fitsNum_small 0 (by decide))
    apply rt_verify hact (ip62 48 (by decide)) (by rw [op62_c1 29 (by decide)]; rfl)
      (by have hgt : decide (Int.ofNat qShard.data.size > Int.ofNat 0) = true := decide_eq_true hqsPos
          rw [hgt]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hBranch) hPost)

/-! ## Section 4: Phase 3 (Loop 1 Leaf SHA-256 Hashing + `MERKLE_PRUNED` `fn 99`) -/

private theorem fn62_loop1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest alt : List ByteArray)
    (qShard leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hqSz : qShard.size = 4 * m) (hlSz : leaves.size = 528 * m) :
    ∀ (k off : Nat) (acc : ByteArray),
      1 ≤ k → off + k = m → acc.size + 36 * k ≤ 10000 →
      RunsTo (15 * k)
        { ops := v2FnOps_62, ip := 55, codeSep := cs,
          stack := qShard.extract (4 * off) (4 * m) :: leaves.extract (528 * off) (528 * m) :: acc :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 70, codeSep := cs,
          stack := ByteArray.empty :: ByteArray.empty ::
                   (acc ++ encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves off k)) :: rest,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 54 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro off acc _ hoff haccSz
    let qRem := qShard.extract (4 * off) (4 * m)
    let lRem := leaves.extract (528 * off) (528 * m)
    have hqRemSz : qRem.size = 4 * (k' + 1) := by
      rw [ba_size_extract qShard (4 * off) (4 * m) (by omega)]; omega
    have hlRemSz : lRem.size = 528 * (k' + 1) := by
      rw [ba_size_extract leaves (528 * off) (528 * m) (by omega)]; omega
    let qIdx4 := qShard.extract (4 * off) (4 * (off + 1))
    let qTail := qShard.extract (4 * (off + 1)) (4 * m)
    let lRaw := leaves.extract (528 * off) (528 * (off + 1))
    let lTail := leaves.extract (528 * (off + 1)) (528 * m)
    have hq0 : qRem.extract 0 4 = qIdx4 := by
      have h := ba_extract_extract qShard (4 * off) (4 * m) 0 4 (by omega) (by omega)
      simpa [qRem, qIdx4, Nat.mul_add, Nat.add_assoc] using h
    have hq1 : qRem.extract 4 qRem.size = qTail := by
      rw [hqRemSz]
      have h := ba_extract_extract qShard (4 * off) (4 * m) 4 (4 * k') (by omega) (by omega)
      rw [show 4 + 4 * k' = 4 * (k' + 1) by omega,
          show 4 * off + 4 = 4 * (off + 1) by omega,
          show 4 * (off + 1) + 4 * k' = 4 * m by omega] at h
      exact h
    have hl0 : lRem.extract 0 528 = lRaw := by
      have h := ba_extract_extract leaves (528 * off) (528 * m) 0 528 (by omega) (by omega)
      simpa [lRem, lRaw, Nat.mul_add, Nat.add_assoc] using h
    have hl1 : lRem.extract 528 lRem.size = lTail := by
      rw [hlRemSz]
      have h := ba_extract_extract leaves (528 * off) (528 * m) 528 (528 * k') (by omega) (by omega)
      rw [show 528 + 528 * k' = 528 * (k' + 1) by omega,
          show 528 * off + 528 = 528 * (off + 1) by omega,
          show 528 * (off + 1) + 528 * k' = 528 * m by omega] at h
      exact h
    have hqIdx4Sz : qIdx4.size = 4 := by
      rw [ba_size_extract qShard (4 * off) (4 * (off + 1)) (by omega)]; omega
    have hhashSz : (Sha256.sha256 lRaw).size = 32 := sha256_size lRaw
    have hpairSz : (qIdx4 ++ Sha256.sha256 lRaw).size = 36 := by
      rw [ba_size_append', hqIdx4Sz, hhashSz]
    have hacc'Sz : (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)).size = acc.size + 36 := by
      rw [ba_size_append', hpairSz]
    have hqTailSz : qTail.data.size = 4 * k' := by
      change qTail.size = 4 * k'
      rw [ba_size_extract qShard (4 * (off + 1)) (4 * m) (by omega)]; omega
    have hBody : RunsTo 14
        { ops := v2FnOps_62, ip := 55, codeSep := cs,
          stack := qRem :: lRem :: acc :: rest, altStack := alt,
          controlStack := .loop 54 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 69, codeSep := cs,
          stack := encodeBool ((4 * k') == 0) :: qTail :: lTail :: (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))) (by decide)
      apply rt_smallInt 4 hact1 (ip62 55 (by decide)) (by rw [op62_c2 6 (by decide)]; rfl)
      apply rt_split hcfg hact1 (ip62 56 (by decide)) (by rw [op62_c2 7 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by rw [hqRemSz]; omega)
      rw [hq0, hq1]
      apply rt_toAlt hact1 (ip62 57 (by decide)) (by rw [op62_c2 8 (by decide)]; rfl)
      apply rt_swap hact1 (ip62 58 (by decide)) (by rw [op62_c2 9 (by decide)]; rfl)
      apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact1 (ip62 59 (by decide)) (by rw [op62_c2 10 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_528]
      apply rt_split hcfg hact1 (ip62 60 (by decide)) (by rw [op62_c2 11 (by decide)]; rfl) (fitsNum_small 528 (by decide)) (by rw [hlRemSz]; omega)
      rw [hl0, hl1]
      apply rt_toAlt hact1 (ip62 61 (by decide)) (by rw [op62_c2 12 (by decide)]; rfl)
      apply rt_sha256 hact1 (ip62 62 (by decide)) (by rw [op62_c2 13 (by decide)]; rfl)
      apply rt_cat hcfg hact1 (ip62 63 (by decide)) (by rw [op62_c2 14 (by decide)]; rfl) (by change (qIdx4 ++ Sha256.sha256 lRaw).size ≤ 10000; omega)
      apply rt_cat hcfg hact1 (ip62 64 (by decide)) (by rw [op62_c2 15 (by decide)]; rfl) (by change (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)).size ≤ 10000; omega)
      apply rt_fromAlt hact1 (ip62 65 (by decide)) (by rw [op62_c2 16 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip62 66 (by decide)) (by rw [op62_c2 17 (by decide)]; rfl)
      apply rt_size hact1 (ip62 67 (by decide)) (by rw [op62_c2 18 (by decide)]; rfl)
      rw [hqTailSz]
      apply rt_not hcfg hact1 (ip62 68 (by decide)) (by rw [op62_c2 19 (by decide)]; rfl) (fitsNum_small (4 * k') (by omega))
      rw [encodeNotInt_nat (4 * k')]
      exact runsTo_refl _
    have hEntryEq : ByteArray.mk (encodeNatFixed 4 (readU32LE qShard (4 * off))).toArray = qIdx4 := by
      unfold readU32LE
      have h4 : 4 * off + 4 = 4 * (off + 1) := by omega
      rw [h4]
      exact encodeNatFixed_decodeNatLE_ba 4 qIdx4 hqIdx4Sz
    cases k' with
    | zero =>
      have hqtEmpty : qTail = ByteArray.empty := by
        apply ba_ext; apply Array.toList_inj.mp
        have hlen : qTail.data.toList.length = 0 := hqTailSz
        exact List.eq_nil_of_length_eq_zero hlen
      have hltEmpty : lTail = ByteArray.empty := by
        apply ba_ext; apply Array.toList_inj.mp
        have hlen : lTail.data.toList.length = 0 := by
          change lTail.size = 0; rw [ba_size_extract leaves (528 * (off + 1)) (528 * m) (by omega)]; omega
        exact List.eq_nil_of_length_eq_zero hlen
      have hExit := runsTo_until_exit
        { ops := v2FnOps_62, ip := 69, codeSep := cs,
          stack := encodeBool true :: qTail :: lTail :: (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        54 ctrl (encodeBool true) _ rfl hact (ip62 69 (by decide)) (by rw [op62_c2 20 (by decide)]; rfl) rfl rfl rfl
      have hEnc : encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves off 1) = qIdx4 ++ Sha256.sha256 lRaw := by
        simp only [roleT0MerkleLeaves, encodeMerkleLeaves, hEntryEq, ba_append_empty_right', lRaw]
      have hbt : ((4 * 0) == 0) = true := rfl
      rw [hbt, hqtEmpty, hltEmpty] at hBody
      rw [hqtEmpty, hltEmpty] at hExit
      rw [hEnc]
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ k'' =>
      have hbf : ((4 * (k'' + 1)) == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_62, ip := 69, codeSep := cs,
          stack := encodeBool false :: qTail :: lTail :: (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        54 ctrl (encodeBool false) _ rfl hact (ip62 69 (by decide)) (by rw [op62_c2 20 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (off + 1) (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) (by omega) (by omega) (by rw [hacc'Sz]; omega)
      have hEnc : acc ++ encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves off (k'' + 2)) =
          (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) ++ encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves (off + 1) (k'' + 1)) := by
        simp only [roleT0MerkleLeaves, encodeMerkleLeaves, hEntryEq, ba_append_assoc', lRaw]
      rw [hEnc]
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem fn62_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (qShard shared sibs leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hmPos : 0 < m) (hmLt : m < 256)
    (hqSz : qShard.size = 4 * m) (hlSz : leaves.size = 528 * m) (hshGe : 32 ≤ shared.size)
    (hmerkle : merklePrunedSpec (shared.extract 0 32) 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs) :
    RunsTo (22 + 15 * m + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs)
      { ops := v2FnOps_62, ip := 49, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk99 := v2FnLookup_of_hasTable htbl v2FnLookup_99
  have hPre : RunsTo 6
      { ops := v2FnOps_62, ip := 49, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 55, codeSep := cs,
        stack := qShard :: leaves :: ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := .loop 54 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 1))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip62 49 (by decide)) (by rw [op62_c2 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 4 hact (ip62 50 (by decide)) (by rw [op62_c2 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 51 (by decide)) (by rw [op62_c2 2 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 2 hact (ip62 52 (by decide)) (by rw [op62_c2 3 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 53 (by decide)) (by rw [op62_c2 4 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    exact runsTo_begin _ rfl hact (ip62 54 (by decide)) (by rw [op62_c2 5 (by decide)]; rfl)
  have hLoop := fn62_loop1 tx idx cfg fn cs ctrl [qShard, shared, sibs, leaves] alt qShard leaves m hcfg hact hqSz hlSz
    m 0 ByteArray.empty hmPos (by omega) (by change 0 + 36 * m ≤ 10000; omega)
  have hqFull : qShard.extract (4 * 0) (4 * m) = qShard := by rw [Nat.mul_zero, ← hqSz]; exact ba_extract_full qShard
  have hlFull : leaves.extract (528 * 0) (528 * m) = leaves := by rw [Nat.mul_zero, ← hlSz]; exact ba_extract_full leaves
  rw [hqFull, hlFull, ba_append_empty_left'] at hLoop
  let layerBlob := encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves 0 m)
  have hPost : RunsTo (16 + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs)
      { ops := v2FnOps_62, ip := 70, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty :: layerBlob :: qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs + 0)))))))))))))))) (by omega)
    apply rt_drop hact (ip62 70 (by decide)) (by rw [op62_c2 21 (by decide)]; rfl)
    apply rt_size hact (ip62 71 (by decide)) (by rw [op62_c2 22 (by decide)]; rfl)
    apply rt_nip hact (ip62 72 (by decide)) (by rw [op62_c2 23 (by decide)]; rfl)
    apply rt_not hcfg hact (ip62 73 (by decide)) (by rw [op62_c2 24 (by decide)]; rfl) (fitsNum_small 0 (by decide))
    apply rt_verify hact (ip62 74 (by decide)) (by rw [op62_c2 25 (by decide)]; rfl)
      (by rw [encodeNotInt_nat 0]; rfl)
    apply rt_smallInt 2 hact (ip62 75 (by decide)) (by rw [op62_c2 26 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 76 (by decide)) (by rw [op62_c2 27 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip62 77 (by decide)) (by rw [op62_c2 28 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_32]
    apply rt_split hcfg hact (ip62 78 (by decide)) (by rw [op62_c2 29 (by decide)]; rfl) (fitsNum_small 32 (by decide)) hshGe
    apply rt_drop hact (ip62 79 (by decide)) (by rw [op62_c2 30 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip62 80 (by decide)) (by rw [op62_c2 31 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_19]
    apply rt_rot hact (ip62 81 (by decide)) (by rw [op62_c2 32 (by decide)]; rfl)
    apply rt_smallInt 5 hact (ip62 82 (by decide)) (by rw [op62_c2 33 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 83 (by decide)) (by rw [op62_c2 34 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x63]) hcfg hact (ip62 84 (by decide)) (by rw [op62_c2 35 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn99_MERKLE_PRUNED hact (ip62 85 (by decide)) (by rw [op62_c2 36 (by decide)]; rfl) hlk99 decode_v2FnBody_99
      ⟨hcfg, rfl, rfl, shared.extract 0 32, 19, roleT0MerkleLeaves qShard leaves 0 m, sibs, [qShard, shared, sibs, leaves],
       hmerkle, rfl, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 5: Phase 4 (Stash `alphas0`, `MK_POW` `fn 97`, Loop 2 `POW5` `fn 98`) -/

/-- Query pair list `[(leaf512_off, ybi_off), ..., (leaf512_{off+k-1}, ybi_{off+k-1})]`. -/
private def roleT0Pairs (qShard leaves : ByteArray) : Nat → Nat → List (ByteArray × Int)
  | _, 0 => []
  | off, k + 1 =>
    (leaves.extract (528 * off) (528 * off + 512), (W25_INV ^ readU32LE qShard (4 * off)) % P) ::
    roleT0Pairs qShard leaves (off + 1) k

private theorem roleT0Pairs_snoc (qShard leaves : ByteArray) (off k : Nat) :
    roleT0Pairs qShard leaves off (k + 1) =
      roleT0Pairs qShard leaves off k ++
      [(leaves.extract (528 * (off + k)) (528 * (off + k) + 512),
        (W25_INV ^ readU32LE qShard (4 * (off + k))) % P)] := by
  induction k generalizing off with
  | zero => simp [roleT0Pairs]
  | succ k' ih =>
    simp only [roleT0Pairs, List.cons_append]
    congr 1
    have h := ih (off + 1)
    rw [show off + 1 + k' = off + (k' + 1) by omega] at h
    exact h

private theorem roleT0MerkleLeaves_mem (qShard leaves : ByteArray) :
    ∀ (k off i : Nat), i < k →
      (readU32LE qShard (4 * (off + i)),
       Sha256.sha256 (leaves.extract (528 * (off + i)) (528 * (off + i + 1)))) ∈
      roleT0MerkleLeaves qShard leaves off k
  | 0, _, _, hi => by omega
  | _ + 1, off, 0, _ => by simp [roleT0MerkleLeaves]
  | k' + 1, off, i' + 1, hi => by
    simp only [roleT0MerkleLeaves, List.mem_cons]
    right
    have h := roleT0MerkleLeaves_mem qShard leaves k' (off + 1) i' (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 i'] using h

private theorem fn62_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest : List ByteArray)
    (qShard leaves : ByteArray) (t4 t3 t2 t1 t0 : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hmLt : m < 256) (hqSz : qShard.size = 4 * m)
    (hqLt : ∀ i : Nat, i < m → readU32LE qShard (4 * i) < 2 ^ 20)
    (ht4 : IsPowTable16 t4 (fun k => (W25_INV ^ (k * 2 ^ 16)) % P))
    (ht3 : IsPowTable16 t3 (fun k => (W25_INV ^ (k * 2 ^ 12)) % P))
    (ht2 : IsPowTable16 t2 (fun k => (W25_INV ^ (k * 2 ^ 8)) % P))
    (ht1 : IsPowTable16 t1 (fun k => (W25_INV ^ (k * 2 ^ 4)) % P))
    (ht0 : IsPowTable16 t0 (fun k => (W25_INV ^ k) % P)) :
    ∀ (k off : Nat) (altAcc : List ByteArray),
      1 ≤ k → off + k = m →
      RunsTo (114 * k)
        { ops := v2FnOps_62, ip := 104, codeSep := cs,
          stack := qShard.extract (4 * off) (4 * m) :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := altAcc, controlStack := .loop 103 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 117, codeSep := cs,
          stack := ByteArray.empty :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := ((roleT0Pairs qShard leaves off k).map (fun p => encodeScriptNum p.2)).reverse ++ altAcc,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 103 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk7 := v2FnLookup_of_hasTable htbl v2FnLookup_7
  have hlk98 := v2FnLookup_of_hasTable htbl v2FnLookup_98
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro off altAcc _ hoff
    let qRem := qShard.extract (4 * off) (4 * m)
    let qIdx4 := qShard.extract (4 * off) (4 * (off + 1))
    let qTail := qShard.extract (4 * (off + 1)) (4 * m)
    have hqRemSz : qRem.size = 4 * (k' + 1) := by
      rw [ba_size_extract qShard (4 * off) (4 * m) (by omega)]; omega
    have hq0 : qRem.extract 0 4 = qIdx4 := by
      have h := ba_extract_extract qShard (4 * off) (4 * m) 0 4 (by omega) (by omega)
      simpa [qRem, qIdx4, Nat.mul_add, Nat.add_assoc] using h
    have hq1 : qRem.extract 4 qRem.size = qTail := by
      rw [hqRemSz]
      have h := ba_extract_extract qShard (4 * off) (4 * m) 4 (4 * k') (by omega) (by omega)
      rw [show 4 + 4 * k' = 4 * (k' + 1) by omega,
          show 4 * off + 4 = 4 * (off + 1) by omega,
          show 4 * (off + 1) + 4 * k' = 4 * m by omega] at h
      exact h
    have hqIdx4Sz : qIdx4.size = 4 := by
      rw [ba_size_extract qShard (4 * off) (4 * (off + 1)) (by omega)]; omega
    have hqTailSz : qTail.data.size = 4 * k' := by
      change qTail.size = 4 * k'
      rw [ba_size_extract qShard (4 * (off + 1)) (4 * m) (by omega)]; omega
    let e : Nat := decodeNatLE qIdx4.data.toList
    have heEq : e = readU32LE qShard (4 * off) := by
      unfold e readU32LE qIdx4
      have h4 : 4 * (off + 1) = 4 * off + 4 := by omega
      rw [h4]
    have heLt : e < 2 ^ 20 := heEq ▸ hqLt off (by omega)
    have hpowEq := pow5_nibbles_eq_pow5Spec W25_INV e
    dsimp only [pow5Spec] at hpowEq
    have hBody : RunsTo 113
        { ops := v2FnOps_62, ip := 104, codeSep := cs,
          stack := qRem :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := altAcc, controlStack := .loop 103 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 116, codeSep := cs,
          stack := encodeBool ((4 * k') == 0) :: qTail :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := encodeScriptNum ((W25_INV ^ e) % P) :: altAcc,
          controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + 98 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
      apply rt_smallInt 4 hact1 (ip62 104 (by decide)) (by rw [op62_c3 18 (by decide)]; rfl)
      apply rt_split hcfg hact1 (ip62 105 (by decide)) (by rw [op62_c3 19 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by rw [hqRemSz]; omega)
      rw [hq0, hq1]
      apply rt_toAlt hact1 (ip62 106 (by decide)) (by rw [op62_c3 20 (by decide)]; rfl)
      apply rt_smallInt 7 hact1 (ip62 107 (by decide)) (by rw [op62_c3 21 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact1 (ip62 108 (by decide)) (by rw [op62_c3 22 (by decide)]; rfl) hlk7 decode_v2FnBody_7
        ⟨hcfg, rfl, rfl, rfl, qIdx4, t4 :: t3 :: t2 :: t1 :: t0 :: rest, by omega, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x62]) hcfg hact1 (ip62 109 (by decide)) (by rw [op62_c3 23 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn98_POW5 hact1 (ip62 110 (by decide)) (by rw [op62_c3 24 (by decide)]; rfl) hlk98 decode_v2FnBody_98
        ⟨hcfg, rfl, rfl, rfl, e, t4, t3, t2, t1, t0,
         (fun k => (W25_INV ^ (k * 2 ^ 16)) % P), (fun k => (W25_INV ^ (k * 2 ^ 12)) % P),
         (fun k => (W25_INV ^ (k * 2 ^ 8)) % P), (fun k => (W25_INV ^ (k * 2 ^ 4)) % P),
         (fun k => (W25_INV ^ k) % P), rest,
         heLt, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
      rw [hpowEq]
      apply rt_fromAlt hact1 (ip62 111 (by decide)) (by rw [op62_c3 25 (by decide)]; rfl)
      apply rt_swap hact1 (ip62 112 (by decide)) (by rw [op62_c3 26 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip62 113 (by decide)) (by rw [op62_c3 27 (by decide)]; rfl)
      apply rt_size hact1 (ip62 114 (by decide)) (by rw [op62_c3 28 (by decide)]; rfl)
      rw [hqTailSz]
      apply rt_not hcfg hact1 (ip62 115 (by decide)) (by rw [op62_c3 29 (by decide)]; rfl) (fitsNum_small (4 * k') (by omega))
      rw [encodeNotInt_nat (4 * k')]
      exact runsTo_refl _
    cases k' with
    | zero =>
      have hqtEmpty : qTail = ByteArray.empty := by
        apply ba_ext; apply Array.toList_inj.mp
        exact List.eq_nil_of_length_eq_zero hqTailSz
      have hExit := runsTo_until_exit
        { ops := v2FnOps_62, ip := 116, codeSep := cs,
          stack := encodeBool true :: qTail :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := encodeScriptNum ((W25_INV ^ e) % P) :: altAcc,
          controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        103 ctrl (encodeBool true) _ rfl hact (ip62 116 (by decide)) (by rw [op62_c3 30 (by decide)]; rfl) rfl rfl rfl
      have hbt : ((4 * 0) == 0) = true := rfl
      rw [hbt, hqtEmpty, heEq] at hBody
      rw [hqtEmpty, heEq] at hExit
      have hAlt1 : ((roleT0Pairs qShard leaves off 1).map (fun p => encodeScriptNum p.2)).reverse ++ altAcc =
          encodeScriptNum ((W25_INV ^ readU32LE qShard (4 * off)) % P) :: altAcc := by
        simp [roleT0Pairs]
      rw [hAlt1]
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ k'' =>
      have hbf : ((4 * (k'' + 1)) == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_62, ip := 116, codeSep := cs,
          stack := encodeBool false :: qTail :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := encodeScriptNum ((W25_INV ^ e) % P) :: altAcc,
          controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        103 ctrl (encodeBool false) _ rfl hact (ip62 116 (by decide)) (by rw [op62_c3 30 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (off + 1) (encodeScriptNum ((W25_INV ^ e) % P) :: altAcc) (by omega) (by omega)
      have hAltEq : ((roleT0Pairs qShard leaves (off + 1) (k'' + 1)).map (fun p => encodeScriptNum p.2)).reverse ++
          (encodeScriptNum ((W25_INV ^ e) % P) :: altAcc) =
          ((roleT0Pairs qShard leaves off (k'' + 2)).map (fun p => encodeScriptNum p.2)).reverse ++ altAcc := by
        simp only [roleT0Pairs, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, heEq]
      rw [hAltEq] at hRec
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem fn62_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (qShard shared sibs leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hmPos : 0 < m) (hmLt : m < 256) (hqSz : qShard.size = 4 * m) (hshGe : 176 ≤ shared.size)
    (hqLt : ∀ i : Nat, i < m → readU32LE qShard (4 * i) < 2 ^ 20) :
    RunsTo (1252 + 114 * m)
      { ops := v2FnOps_62, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((roleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk97 := v2FnLookup_of_hasTable htbl v2FnLookup_97
  have hw25C : FpCanon W25_INV := by unfold FpCanon W25_INV P; decide
  rcases mkPowTablesSpec_5_isPowTable16 W25_INV hw25C with ⟨t4, t3, t2, t1, t0, hmkEq, ht4, ht3, ht2, ht1, ht0⟩
  have hrem32Sz : (shared.extract 32 shared.size).size = shared.size - 32 := by
    rw [ba_size_extract shared 32 shared.size (by omega)]; omega
  have halphasEq : (shared.extract 32 shared.size).extract 0 144 = shared.extract 32 176 :=
    ba_extract_extract shared 32 shared.size 0 144 (by omega) (by omega)
  have hPre : RunsTo 1248
      { ops := v2FnOps_62, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 104, codeSep := cs,
        stack := qShard :: t4 :: t3 :: t2 :: t1 :: t0 :: qShard :: shared :: sibs :: leaves :: [],
        altStack := ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (5 + 245 * 5) + (1 + (1 + 1))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (ip62 86 (by decide)) (by rw [op62_c3 0 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 87 (by decide)) (by rw [op62_c3 1 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip62 88 (by decide)) (by rw [op62_c3 2 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_32]
    apply rt_split hcfg hact (ip62 89 (by decide)) (by rw [op62_c3 3 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by omega)
    apply rt_nip hact (ip62 90 (by decide)) (by rw [op62_c3 4 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (ip62 91 (by decide)) (by rw [op62_c3 5 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_144]
    apply rt_split hcfg hact (ip62 92 (by decide)) (by rw [op62_c3 6 (by decide)]; rfl) (fitsNum_small 144 (by decide)) (by rw [hrem32Sz]; omega)
    rw [halphasEq]
    apply rt_drop hact (ip62 93 (by decide)) (by rw [op62_c3 7 (by decide)]; rfl)
    apply rt_toAlt hact (ip62 94 (by decide)) (by rw [op62_c3 8 (by decide)]; rfl)
    apply rt_op1Negate hact (ip62 95 (by decide)) (by rw [op62_c3 9 (by decide)]; rfl)
    apply rt_toAlt hact (ip62 96 (by decide)) (by rw [op62_c3 10 (by decide)]; rfl)
    apply rt_push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00])
      hcfg hact (ip62 97 (by decide)) (by rw [op62_c3 11 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_w25Inv]
    apply rt_smallInt 5 hact (ip62 98 (by decide)) (by rw [op62_c3 12 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x61]) hcfg hact (ip62 99 (by decide)) (by rw [op62_c3 13 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn97_MK_POW hact (ip62 100 (by decide)) (by rw [op62_c3 14 (by decide)]; rfl) hlk97 decode_v2FnBody_97
      ⟨hcfg, htbl, rfl, rfl, 5, W25_INV, [qShard, shared, sibs, leaves], by decide, by decide, hw25C, rfl, rfl, rfl⟩
    rw [hmkEq]
    dsimp only [List.cons_append, List.nil_append]
    apply rt_smallInt 5 hact (ip62 101 (by decide)) (by rw [op62_c3 15 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 102 (by decide)) (by rw [op62_c3 16 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    exact runsTo_begin _ rfl hact (ip62 103 (by decide)) (by rw [op62_c3 17 (by decide)]; rfl)
  have hLoop := fn62_loop2 tx idx cfg fn cs ctrl [qShard, shared, sibs, leaves]
    qShard leaves t4 t3 t2 t1 t0 m hcfg htbl hact hmLt hqSz hqLt ht4 ht3 ht2 ht1 ht0
    m 0 (ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt) hmPos (by omega)
  have hqFull : qShard.extract (4 * 0) (4 * m) = qShard := by rw [Nat.mul_zero, ← hqSz]; exact ba_extract_full qShard
  rw [hqFull] at hLoop
  have hPost : RunsTo 4
      { ops := v2FnOps_62, ip := 117, codeSep := cs,
        stack := ByteArray.empty :: t4 :: t3 :: t2 :: t1 :: t0 :: qShard :: shared :: sibs :: leaves :: [],
        altStack := ((roleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((roleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_drop hact (ip62 117 (by decide)) (by rw [op62_c3 31 (by decide)]; rfl)
    apply rt_2drop hact (ip62 118 (by decide)) (by rw [op62_c3 32 (by decide)]; rfl)
    apply rt_2drop hact (ip62 119 (by decide)) (by rw [op62_c3 33 (by decide)]; rfl)
    apply rt_drop hact (ip62 120 (by decide)) (by rw [op62_c3 34 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 6: Phase 5 (Loop 3 Pairing `(leaf512_i, ybi_i)`) -/

/-- Stack encoding of `(leaf512, ybi)` pairs: `ybi_0 :: leaf512_0 :: ... :: ybi_{k-1} :: leaf512_{k-1}`. -/
private def encodePairsStk : List (ByteArray × Int) → List ByteArray
  | [] => []
  | (leaf, ybi) :: rest => encodeScriptNum ybi :: leaf :: encodePairsStk rest

private theorem encodePairsStk_append (a b : List (ByteArray × Int)) :
    encodePairsStk (a ++ b) = encodePairsStk a ++ encodePairsStk b := by
  induction a with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨leaf, ybi⟩
    simp only [List.cons_append, encodePairsStk, ih]

private theorem fn62_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (altRest : List ByteArray)
    (qShard leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hmLt : m < 256) (hlSz : leaves.size = 528 * m) :
    ∀ (k : Nat) (stkAcc : List ByteArray),
      1 ≤ k → k ≤ m →
      RunsTo (12 * k)
        { ops := v2FnOps_62, ip := 125, codeSep := cs,
          stack := leaves.extract 0 (528 * k) :: stkAcc,
          altStack := ((roleT0Pairs qShard leaves 0 k).map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 137, codeSep := cs,
          stack := ByteArray.empty :: (encodePairsStk (roleT0Pairs qShard leaves 0 k) ++ stkAcc),
          altStack := altRest, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 124 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k' ih =>
    intro stkAcc _ hkle
    let lPref := leaves.extract 0 (528 * (k' + 1))
    let lInit := leaves.extract 0 (528 * k')
    let lLast528 := leaves.extract (528 * k') (528 * (k' + 1))
    let leaf512 := leaves.extract (528 * k') (528 * k' + 512)
    let ybi := (W25_INV ^ readU32LE qShard (4 * k')) % P
    have hlPrefSz : lPref.data.size = 528 * (k' + 1) := by
      change lPref.size = 528 * (k' + 1)
      rw [ba_size_extract leaves 0 (528 * (k' + 1)) (by omega)]; omega
    have hsubEq : Int.ofNat (528 * (k' + 1)) - Int.ofNat 528 = Int.ofNat (528 * k') := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hsp0 : lPref.extract 0 (528 * k') = lInit := by
      have h := ba_extract_extract leaves 0 (528 * (k' + 1)) 0 (528 * k') (by omega) (by omega)
      simpa [lPref, lInit] using h
    have hsp1 : lPref.extract (528 * k') lPref.size = lLast528 := by
      change lPref.extract (528 * k') lPref.data.size = lLast528
      rw [hlPrefSz]
      have h := ba_extract_extract leaves 0 (528 * (k' + 1)) (528 * k') 528 (by omega) (by omega)
      simpa [lPref, lLast528, show 528 * k' + 528 = 528 * (k' + 1) by omega] using h
    have hlLastSz : lLast528.size = 528 := by
      rw [ba_size_extract leaves (528 * k') (528 * (k' + 1)) (by omega)]; omega
    have hl512Eq : lLast528.extract 0 512 = leaf512 := by
      have h := ba_extract_extract leaves (528 * k') (528 * (k' + 1)) 0 512 (by omega) (by omega)
      simpa [lLast528, leaf512] using h
    have hlInitSz : lInit.data.size = 528 * k' := by
      change lInit.size = 528 * k'
      rw [ba_size_extract leaves 0 (528 * k') (by omega)]; omega
    have hAltSplit : ((roleT0Pairs qShard leaves 0 (k' + 1)).map (fun p => encodeScriptNum p.2)).reverse ++ altRest =
        encodeScriptNum ybi :: (((roleT0Pairs qShard leaves 0 k').map (fun p => encodeScriptNum p.2)).reverse ++ altRest) := by
      rw [roleT0Pairs_snoc]
      simp only [Nat.zero_add, List.map_append, List.map_cons, List.map_nil,
                 List.reverse_append, List.reverse_cons, List.reverse_nil,
                 List.nil_append, List.singleton_append, List.cons_append, ybi]
    rw [hAltSplit]
    have hBody : RunsTo 11
        { ops := v2FnOps_62, ip := 125, codeSep := cs,
          stack := lPref :: stkAcc,
          altStack := encodeScriptNum ybi :: (((roleT0Pairs qShard leaves 0 k').map (fun p => encodeScriptNum p.2)).reverse ++ altRest),
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 136, codeSep := cs,
          stack := encodeBool ((528 * k') == 0) :: lInit :: encodeScriptNum ybi :: leaf512 :: stkAcc,
          altStack := ((roleT0Pairs qShard leaves 0 k').map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
      apply rt_size hact1 (ip62 125 (by decide)) (by rw [op62_c4 4 (by decide)]; rfl)
      rw [hlPrefSz]
      apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact1 (ip62 126 (by decide)) (by rw [op62_c4 5 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_528]
      apply rt_sub hcfg hact1 (ip62 127 (by decide)) (by rw [op62_c4 6 (by decide)]; rfl)
        (fitsNum_small (528 * (k' + 1)) (by omega)) (fitsNum_small 528 (by decide))
        (by rw [hsubEq]; exact fitsNum_small (528 * k') (by omega))
      rw [hsubEq]
      apply rt_split hcfg hact1 (ip62 128 (by decide)) (by rw [op62_c4 7 (by decide)]; rfl)
        (fitsNum_small (528 * k') (by omega)) (by change 528 * k' ≤ lPref.data.size; rw [hlPrefSz]; omega)
      rw [hsp0, hsp1]
      apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x02]) hcfg hact1 (ip62 129 (by decide)) (by rw [op62_c4 8 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_512]
      apply rt_split hcfg hact1 (ip62 130 (by decide)) (by rw [op62_c4 9 (by decide)]; rfl)
        (fitsNum_small 512 (by decide)) (by rw [hlLastSz]; decide)
      rw [hl512Eq]
      apply rt_drop hact1 (ip62 131 (by decide)) (by rw [op62_c4 10 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip62 132 (by decide)) (by rw [op62_c4 11 (by decide)]; rfl)
      apply rt_rot hact1 (ip62 133 (by decide)) (by rw [op62_c4 12 (by decide)]; rfl)
      apply rt_size hact1 (ip62 134 (by decide)) (by rw [op62_c4 13 (by decide)]; rfl)
      rw [hlInitSz]
      apply rt_not hcfg hact1 (ip62 135 (by decide)) (by rw [op62_c4 14 (by decide)]; rfl) (fitsNum_small (528 * k') (by omega))
      rw [encodeNotInt_nat (528 * k')]
      exact runsTo_refl _
    cases k' with
    | zero =>
      have hlInitEmpty : lInit = ByteArray.empty := by
        apply ba_ext; apply Array.toList_inj.mp
        exact List.eq_nil_of_length_eq_zero hlInitSz
      have hExit := runsTo_until_exit
        { ops := v2FnOps_62, ip := 136, codeSep := cs,
          stack := encodeBool true :: lInit :: encodeScriptNum ybi :: leaf512 :: stkAcc,
          altStack := ((roleT0Pairs qShard leaves 0 0).map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        124 ctrl (encodeBool true) _ rfl hact (ip62 136 (by decide)) (by rw [op62_c4 15 (by decide)]; rfl) rfl rfl rfl
      have hbt : ((528 * 0) == 0) = true := rfl
      rw [hbt, hlInitEmpty] at hBody
      rw [hlInitEmpty] at hExit
      have hStk1 : encodePairsStk (roleT0Pairs qShard leaves 0 1) ++ stkAcc =
          encodeScriptNum ybi :: leaf512 :: stkAcc := by
        simp [roleT0Pairs, encodePairsStk, leaf512, ybi]
      rw [hStk1]
      exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
    | succ k'' =>
      have hbf : ((528 * (k'' + 1)) == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_62, ip := 136, codeSep := cs,
          stack := encodeBool false :: lInit :: encodeScriptNum ybi :: leaf512 :: stkAcc,
          altStack := ((roleT0Pairs qShard leaves 0 (k'' + 1)).map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        124 ctrl (encodeBool false) _ rfl hact (ip62 136 (by decide)) (by rw [op62_c4 15 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (encodeScriptNum ybi :: leaf512 :: stkAcc) (by omega) (by omega)
      have hStkEq : encodePairsStk (roleT0Pairs qShard leaves 0 (k'' + 1)) ++ (encodeScriptNum ybi :: leaf512 :: stkAcc) =
          encodePairsStk (roleT0Pairs qShard leaves 0 (k'' + 2)) ++ stkAcc := by
        conv => rhs; rw [roleT0Pairs_snoc, encodePairsStk_append]
        simp only [Nat.zero_add, encodePairsStk, List.append_assoc, List.cons_append, List.nil_append, leaf512, ybi]
      rw [hStkEq] at hRec
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem fn62_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (qShard shared sibs leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hmPos : 0 < m) (hmLt : m < 256) (hlSz : leaves.size = 528 * m) :
    RunsTo (7 + 12 * m)
      { ops := v2FnOps_62, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((roleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 140, codeSep := cs,
        stack := encodePairsStk (roleT0Pairs qShard leaves 0 m) ++
                 ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 4
      { ops := v2FnOps_62, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((roleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 125, codeSep := cs,
        stack := leaves :: ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := ((roleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 1))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip62 121 (by decide)) (by rw [op62_c4 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 4 hact (ip62 122 (by decide)) (by rw [op62_c4 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip62 123 (by decide)) (by rw [op62_c4 2 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    exact runsTo_begin _ rfl hact (ip62 124 (by decide)) (by rw [op62_c4 3 (by decide)]; rfl)
  have hLoop := fn62_loop3 tx idx cfg fn cs ctrl (ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt)
    qShard leaves m hcfg hact hmLt hlSz m (ByteArray.empty :: qShard :: shared :: sibs :: leaves :: []) hmPos (Nat.le_refl m)
  have hlFull : leaves.extract 0 (528 * m) = leaves := by rw [← hlSz]; exact ba_extract_full leaves
  rw [hlFull] at hLoop
  have hPost : RunsTo 3
      { ops := v2FnOps_62, ip := 137, codeSep := cs,
        stack := ByteArray.empty :: (encodePairsStk (roleT0Pairs qShard leaves 0 m) ++
                 ByteArray.empty :: qShard :: shared :: sibs :: leaves :: []),
        altStack := ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 140, codeSep := cs,
        stack := encodePairsStk (roleT0Pairs qShard leaves 0 m) ++
                 ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_drop hact (ip62 137 (by decide)) (by rw [op62_c4 16 (by decide)]; rfl)
    apply rt_fromAlt hact (ip62 138 (by decide)) (by rw [op62_c4 17 (by decide)]; rfl)
    apply rt_drop hact (ip62 139 (by decide)) (by rw [op62_c4 18 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 7: Phase 6 (Unpack `alphas0` into 14 Hoisted Kronecker Items + Loop 4) -/

private def hoistedAlphas (a0 a1 a2 a3 a4 a5 : EF3) : List ByteArray :=
  [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
   encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
   encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
   encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1,
   encodeScriptNum (pack17 a1), encodeScriptNum (pack17 a0)]

private theorem fn62_loop4_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest alt : List ByteArray)
    (buf : ByteArray) (k : Nat)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hkLe : k ≤ 4) (hbufSz : buf.size = 24 * (k + 1))
    (hcan : (decodeEF3_24 (buf.extract 0 24)).canonical) :
    let a := decodeEF3_24 (buf.extract 0 24)
    let rem := buf.extract 24 buf.size
    RunsTo 99
      { ops := v2FnOps_62, ip := 160, codeSep := cs,
        stack := buf :: rest, altStack := alt,
        controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 170, codeSep := cs,
        stack := encodeBool ((24 * k) == 0) :: rem ::
                 encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest,
        altStack := alt, controlStack := .loop 159 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hact1 : executionIsActive (.loop 159 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk23 := v2FnLookup_of_hasTable htbl v2FnLookup_23
  have hchSz : (buf.extract 0 24).size = 24 := by
    rw [ba_size_extract buf 0 24 (by omega)]; omega
  have hremSz : (buf.extract 24 buf.size).data.size = 24 * k := by
    change (buf.extract 24 buf.size).size = 24 * k
    rw [ba_size_extract buf 24 buf.size (by omega)]; omega
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 65 + (1 + (1 + (1 + 0)))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (ip62 160 (by decide)) (by rw [op62_c5 20 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_24]
  apply rt_split hcfg hact1 (ip62 161 (by decide)) (by rw [op62_c5 21 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
  apply rt_toAlt hact1 (ip62 162 (by decide)) (by rw [op62_c5 22 (by decide)]; rfl)
  apply rt_smallInt 5 hact1 (ip62 163 (by decide)) (by rw [op62_c5 23 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact1 (ip62 164 (by decide)) (by rw [op62_c5 24 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, buf.extract 0 24, rest, hchSz, hcan, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact1 (ip62 165 (by decide)) (by rw [op62_c5 25 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn23_COLSK hact1 (ip62 166 (by decide)) (by rw [op62_c5 26 (by decide)]; rfl) hlk23 decode_v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 (buf.extract 0 24), rest, hcan, rfl, rfl⟩
  apply rt_fromAlt hact1 (ip62 167 (by decide)) (by rw [op62_c5 27 (by decide)]; rfl)
  apply rt_size hact1 (ip62 168 (by decide)) (by rw [op62_c5 28 (by decide)]; rfl)
  rw [hremSz]
  apply rt_not hcfg hact1 (ip62 169 (by decide)) (by rw [op62_c5 29 (by decide)]; rfl) (fitsNum_small (24 * k) (by omega))
  rw [encodeNotInt_nat (24 * k)]
  exact runsTo_refl _

private theorem fn62_phase6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest alt : List ByteArray)
    (shared : ByteArray) (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn)
    (hact : executionIsActive ctrl = true) (hshGe : 176 ≤ shared.size)
    (ha0 : (roleT0Alpha shared 0).canonical) (ha1 : (roleT0Alpha shared 1).canonical)
    (ha2 : (roleT0Alpha shared 2).canonical) (ha3 : (roleT0Alpha shared 3).canonical)
    (ha4 : (roleT0Alpha shared 4).canonical) (ha5 : (roleT0Alpha shared 5).canonical) :
    RunsTo 487
      { ops := v2FnOps_62, ip := 140, codeSep := cs,
        stack := rest, altStack := shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 172, codeSep := cs,
        stack := hoistedAlphas (roleT0Alpha shared 0) (roleT0Alpha shared 1)
                   (roleT0Alpha shared 2) (roleT0Alpha shared 3)
                   (roleT0Alpha shared 4) (roleT0Alpha shared 5) ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk47 := v2FnLookup_of_hasTable htbl v2FnLookup_47
  let al := shared.extract 32 176
  let a0 := roleT0Alpha shared 0; let a1 := roleT0Alpha shared 1
  let a2 := roleT0Alpha shared 2; let a3 := roleT0Alpha shared 3
  let a4 := roleT0Alpha shared 4; let a5 := roleT0Alpha shared 5
  have halSz : al.size = 144 := by rw [ba_size_extract shared 32 176 (by omega)]; omega
  have hex : ∀ s len : Nat, s + len ≤ 144 → al.extract s (s + len) = shared.extract (32 + s) (32 + s + len) :=
    fun s len hle => ba_extract_extract shared 32 176 s len (by omega) (by omega)
  have hsliceTail : ∀ s : Nat, s ≤ 144 → (al.extract s 144).size = 144 - s := fun s hs => by
    rw [ba_size_extract al s 144 (by omega)]; omega
  have hsliceHead : ∀ s : Nat, s + 24 ≤ 144 → (al.extract s 144).extract 0 24 = shared.extract (32 + s) (32 + s + 24) := by
    intro s hs
    have h1 := ba_extract_extract al s 144 0 24 (by omega) (by omega)
    rw [Nat.add_zero] at h1
    rw [h1]; exact hex s 24 hs
  have hsliceNext : ∀ s : Nat, s + 24 ≤ 144 →
      (al.extract s 144).extract 24 (al.extract s 144).size = al.extract (s + 24) 144 := by
    intro s hs
    rw [hsliceTail s (by omega)]
    have h1 := ba_extract_extract al s 144 24 (144 - (s + 24)) (by omega) (by omega)
    rw [show 24 + (144 - (s + 24)) = 144 - s by omega, show s + 24 + (144 - (s + 24)) = 144 by omega] at h1
    exact h1
  have hfits47 : ∀ a : EF3, a.canonical →
      FitsNum a.c1 ∧ FitsNum a.c2 ∧ FitsNum (a.c2 * B136) ∧
      FitsNum (a.c1 + a.c2 * B136) ∧ FitsNum ((a.c1 + a.c2 * B136) * B136) ∧
      FitsNum (a.c0 + (a.c1 + a.c2 * B136) * B136) := by
    intro a ha
    have h1 : FitsNum a.c1 := fitsNum_canon ha.2.1
    have h2 : FitsNum a.c2 := fitsNum_canon ha.2.2
    have h3 : FitsNum (a.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg ha.2.2.1 (by decide))
        (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
    have h4 : FitsNum (a.c1 + a.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P + P * B136)
        (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide)))
        (by have := ha.2.1.2; have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < B136); omega) (by decide)
    have h5 : FitsNum ((a.c1 + a.c2 * B136) * B136) :=
      fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
        (Int.mul_nonneg (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide))) (by decide))
        (Int.mul_lt_mul_of_pos_right
          (by have := ha.2.1.2; have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < B136); omega) (by decide)) (by decide)
    have h6 : FitsNum (a.c0 + (a.c1 + a.c2 * B136) * B136) := by
      rw [pack17_eq_horner a]
      exact packedBound_fitsNum (by decide) (pack17_packedBound a ha)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hf0 := hfits47 a0 ha0
  have hf1 := hfits47 a1 ha1
  have hPre : RunsTo 86
      { ops := v2FnOps_62, ip := 140, codeSep := cs,
        stack := rest, altStack := al :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 160, codeSep := cs,
        stack := al.extract 48 144 :: encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
        altStack := alt, controlStack := .loop 159 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 9 + (1 + (1 +
        (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 9 + (1 + (1 + 1))))))))))))))))))) (by decide)
    apply rt_fromAlt hact (ip62 140 (by decide)) (by rw [op62_c5 0 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip62 141 (by decide)) (by rw [op62_c5 1 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_24]
    apply rt_split hcfg hact (ip62 142 (by decide)) (by rw [op62_c5 2 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
    rw [halSz, show al.extract 0 24 = shared.extract 32 56 from hex 0 24 (by decide)]
    apply rt_swap hact (ip62 143 (by decide)) (by rw [op62_c5 3 (by decide)]; rfl)
    apply rt_smallInt 5 hact (ip62 144 (by decide)) (by rw [op62_c5 4 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn5_UNP_EF hact (ip62 145 (by decide)) (by rw [op62_c5 5 (by decide)]; rfl) hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, shared.extract 32 56, al.extract 24 144 :: rest,
       by rw [ba_size_extract shared 32 56 (by omega)]; omega, ha0, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (ip62 146 (by decide)) (by rw [op62_c5 6 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn47_PACK17_HORNER_PART hact (ip62 147 (by decide)) (by rw [op62_c5 7 (by decide)]; rfl) hlk47 decode_v2FnBody_47
      ⟨hcfg, htbl, rfl, rfl, rfl, a0.c1, a0.c2, encodeScriptNum a0.c0 :: al.extract 24 144 :: rest,
       hf0.1, hf0.2.1, hf0.2.2.1, hf0.2.2.2.1, hf0.2.2.2.2.1, rfl, rfl⟩
    apply rt_add hcfg hact (ip62 148 (by decide)) (by rw [op62_c5 8 (by decide)]; rfl)
      (fitsNum_canon ha0.1) hf0.2.2.2.2.1 hf0.2.2.2.2.2
    rw [pack17_eq_horner a0]
    apply rt_swap hact (ip62 149 (by decide)) (by rw [op62_c5 9 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip62 150 (by decide)) (by rw [op62_c5 10 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_24]
    apply rt_split hcfg hact (ip62 151 (by decide)) (by rw [op62_c5 11 (by decide)]; rfl)
      (fitsNum_small 24 (by decide)) (by rw [hsliceTail 24 (by decide)]; decide)
    rw [hsliceHead 24 (by decide), hsliceNext 24 (by decide)]
    apply rt_swap hact (ip62 152 (by decide)) (by rw [op62_c5 12 (by decide)]; rfl)
    apply rt_smallInt 5 hact (ip62 153 (by decide)) (by rw [op62_c5 13 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn5_UNP_EF hact (ip62 154 (by decide)) (by rw [op62_c5 14 (by decide)]; rfl) hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, shared.extract 56 80, al.extract 48 144 :: encodeScriptNum (pack17 a0) :: rest,
       by rw [ba_size_extract shared 56 80 (by omega)]; omega, ha1, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (ip62 155 (by decide)) (by rw [op62_c5 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn47_PACK17_HORNER_PART hact (ip62 156 (by decide)) (by rw [op62_c5 16 (by decide)]; rfl) hlk47 decode_v2FnBody_47
      ⟨hcfg, htbl, rfl, rfl, rfl, a1.c1, a1.c2, encodeScriptNum a1.c0 :: al.extract 48 144 :: encodeScriptNum (pack17 a0) :: rest,
       hf1.1, hf1.2.1, hf1.2.2.1, hf1.2.2.2.1, hf1.2.2.2.2.1, rfl, rfl⟩
    apply rt_add hcfg hact (ip62 157 (by decide)) (by rw [op62_c5 17 (by decide)]; rfl)
      (fitsNum_canon ha1.1) hf1.2.2.2.2.1 hf1.2.2.2.2.2
    rw [pack17_eq_horner a1]
    apply rt_swap hact (ip62 158 (by decide)) (by rw [op62_c5 18 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (ip62 159 (by decide)) (by rw [op62_c5 19 (by decide)]; rfl)
  -- Unroll the 4 fixed Loop 4 iterations for a2, a3, a4, a5!
  let stk0 := encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
  let stk1 := encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: stk0
  let stk2 := encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 :: stk1
  let stk3 := encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 :: stk2
  let stk4 := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 :: stk3
  have hIter2 := fn62_loop4_step tx idx cfg fn cs ctrl stk0 alt (al.extract 48 144) 3 hcfg htbl hact (by decide)
    (hsliceTail 48 (by decide)) (by rw [hsliceHead 48 (by decide)]; exact ha2)
  dsimp only at hIter2; rw [hsliceHead 48 (by decide), hsliceNext 48 (by decide)] at hIter2
  have hC2 := runsTo_until_continue
    { ops := v2FnOps_62, ip := 170, codeSep := cs, stack := encodeBool false :: al.extract 72 144 :: stk1,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool false) _ rfl hact (ip62 170 (by decide)) (by rw [op62_c5 30 (by decide)]; rfl) rfl rfl rfl
  have hIter3 := fn62_loop4_step tx idx cfg fn cs ctrl stk1 alt (al.extract 72 144) 2 hcfg htbl hact (by decide)
    (hsliceTail 72 (by decide)) (by rw [hsliceHead 72 (by decide)]; exact ha3)
  dsimp only at hIter3; rw [hsliceHead 72 (by decide), hsliceNext 72 (by decide)] at hIter3
  have hC3 := runsTo_until_continue
    { ops := v2FnOps_62, ip := 170, codeSep := cs, stack := encodeBool false :: al.extract 96 144 :: stk2,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool false) _ rfl hact (ip62 170 (by decide)) (by rw [op62_c5 30 (by decide)]; rfl) rfl rfl rfl
  have hIter4 := fn62_loop4_step tx idx cfg fn cs ctrl stk2 alt (al.extract 96 144) 1 hcfg htbl hact (by decide)
    (hsliceTail 96 (by decide)) (by rw [hsliceHead 96 (by decide)]; exact ha4)
  dsimp only at hIter4; rw [hsliceHead 96 (by decide), hsliceNext 96 (by decide)] at hIter4
  have hC4 := runsTo_until_continue
    { ops := v2FnOps_62, ip := 170, codeSep := cs, stack := encodeBool false :: al.extract 120 144 :: stk3,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool false) _ rfl hact (ip62 170 (by decide)) (by rw [op62_c5 30 (by decide)]; rfl) rfl rfl rfl
  have hIter5 := fn62_loop4_step tx idx cfg fn cs ctrl stk3 alt (al.extract 120 144) 0 hcfg htbl hact (by decide)
    (hsliceTail 120 (by decide)) (by rw [hsliceHead 120 (by decide)]; exact ha5)
  dsimp only at hIter5; rw [hsliceHead 120 (by decide), hsliceNext 120 (by decide)] at hIter5
  have hE5 := runsTo_until_exit
    { ops := v2FnOps_62, ip := 170, codeSep := cs, stack := encodeBool true :: al.extract 144 144 :: stk4,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool true) _ rfl hact (ip62 170 (by decide)) (by rw [op62_c5 30 (by decide)]; rfl) rfl rfl rfl
  have hDrop := step1_drop
    { ops := v2FnOps_62, ip := 171, codeSep := cs, stack := al.extract 144 144 :: stk4,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (al.extract 144 144) stk4 rfl hact (ip62 171 (by decide)) (by rw [op62_c5 31 (by decide)]; rfl) rfl
  have hL2 := runsTo_trans hIter2 hC2
  have hL3 := runsTo_trans hIter3 hC3
  have hL4 := runsTo_trans hIter4 hC4
  have hL5 := runsTo_trans (runsTo_trans hIter5 hE5) hDrop
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hL2) hL3) hL4) hL5)

/-! ## Section 8: Phase 7 (Loop 5 `FOLD_T0_BASE_K6` `fn 102` + `UNPK_SK` `fn 4`) -/

/-- AltStack encoding of folded query results `[(u, f), ...]`: `u :: f.c0 :: f.c1 :: f.c2 :: ...`. -/
private def encodeFoldedAlt : List (Int × EF3) → List ByteArray
  | [] => []
  | (u, f) :: rest =>
    encodeScriptNum u :: encodeScriptNum f.c0 :: encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: encodeFoldedAlt rest

private def foldPairItem (a0 a1 a2 a3 a4 a5 : EF3) (p : ByteArray × Int) : Int × EF3 :=
  ((p.2 ^ 64) % P, foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 p.1 p.2)

private theorem fn62_loop5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest : List ByteArray)
    (a0 a1 a2 a3 a4 a5 : EF3)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (ha0 : a0.canonical) (ha1 : a1.canonical) (ha2 : a2.canonical)
    (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical) :
    ∀ (xs : List (ByteArray × Int)) (altAcc : List ByteArray),
      xs ≠ [] →
      (∀ p ∈ xs, p.1.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE p.1 (8 * j))) ∧ 0 < p.2 ∧ p.2 < P) →
      RunsTo (2807 * xs.length)
        { ops := v2FnOps_62, ip := 175, codeSep := cs,
          stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (encodePairsStk xs ++ ByteArray.empty :: baseRest),
          altStack := altAcc, controlStack := .loop 174 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 198, codeSep := cs,
          stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (ByteArray.empty :: baseRest),
          altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ altAcc,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 174 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk102 := v2FnLookup_of_hasTable htbl v2FnLookup_102
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  let H := hoistedAlphas a0 a1 a2 a3 a4 a5
  have hHlen : H.length = 14 := rfl
  intro xs
  induction xs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons p tl ih =>
    intro altAcc _ hvalid
    rcases p with ⟨leaf, ybi⟩
    have hpv := hvalid (leaf, ybi) (List.mem_cons_self)
    rcases hpv with ⟨hleafSz, hleafCan, hybiPos, hybiLt⟩
    have hybiC : FpCanon ybi := ⟨by omega, hybiLt⟩
    let res := foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi
    have hpb := foldT0BaseK6Spec_packedBound a0 a1 a2 a3 a4 a5 leaf ybi ha2 ha3 ha4 ha5 hleafSz hleafCan
    have hunp := unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi ha2 ha3 ha4 ha5 hleafSz hleafCan
    have huEq := foldT0BaseK6Spec_u_eq_pow64 a0 a1 a2 a3 a4 a5 leaf ybi
    rcases hpb with ⟨x0, x1, x2, hx0, hx1, hx2, hres1Eq⟩
    have hMlt : 109 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h256_17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have hEF : EF3.mk (Int.ofNat x0 % P) (Int.ofNat x1 % P) (Int.ofNat x2 % P) =
        foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi := by
      rw [← hunp, hres1Eq]
      exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
    let f := foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi
    have hf0 : Int.ofNat x0 % P = f.c0 := congrArg EF3.c0 hEF
    have hf1 : Int.ofNat x1 % P = f.c1 := congrArg EF3.c1 hEF
    have hf2 : Int.ofNat x2 % P = f.c2 := congrArg EF3.c2 hEF
    let tailStk := encodePairsStk tl ++ ByteArray.empty :: baseRest
    have hrm1 : removeAt 15 (H ++ (encodeScriptNum ybi :: leaf :: tailStk)) =
        some (leaf, H ++ (encodeScriptNum ybi :: tailStk)) :=
      removeAt_append_right 14 H (encodeScriptNum ybi :: leaf :: tailStk) 1 leaf (encodeScriptNum ybi :: tailStk) hHlen rfl
    have hrm2 : removeAt 15 (leaf :: (H ++ (encodeScriptNum ybi :: tailStk))) =
        some (encodeScriptNum ybi, leaf :: (H ++ tailStk)) := by
      change removeAt (14 + 1) ((leaf :: H) ++ (encodeScriptNum ybi :: tailStk)) =
             some (encodeScriptNum ybi, (leaf :: H) ++ tailStk)
      exact removeAt_append_right 15 (leaf :: H) (encodeScriptNum ybi :: tailStk) 0 (encodeScriptNum ybi) tailStk (by simp [hHlen]) rfl
    have hNextHead : ∃ topNext, tailStk = topNext :: tailStk.tail ∧
        (if tl = [] then topNext = ByteArray.empty else topNext.data.size ≠ 0) := by
      cases tl with
      | nil => exact ⟨ByteArray.empty, rfl, rfl⟩
      | cons p2 tl2 =>
        have hp2 := hvalid p2 (List.mem_cons_of_mem _ (List.mem_cons_self))
        exact ⟨encodeScriptNum p2.2, rfl, encodeScriptNum_pos_size_ne_zero p2.2 hp2.2.2.1⟩
    rcases hNextHead with ⟨topNext, htailEq, htopProp⟩
    have hpick14 : (H ++ tailStk)[14]? = some topNext := by
      rw [htailEq]; exact list_getElem_append_right_exact H (topNext :: tailStk.tail) hHlen topNext tailStk.tail
    have htopFit : FitsNum (Int.ofNat topNext.data.size) := by
      cases tl with
      | nil =>
        simp only [↓reduceIte] at htopProp; rw [htopProp]; exact fitsNum_small 0 (by decide)
      | cons p2 tl2 =>
        have hp2 := hvalid p2 (List.mem_cons_of_mem _ (List.mem_cons_self))
        have htopEq : topNext = encodeScriptNum p2.2 := by
          simp only [tailStk, encodePairsStk, List.cons_append] at htailEq
          exact (List.cons.inj htailEq).1.symm
        rw [htopEq]
        have hfit := fitsNum_canon (⟨by omega, hp2.2.2.2⟩ : FpCanon p2.2)
        have hsz : (encodeScriptNum p2.2).data.size ≤ 10000 := hfit
        exact fitsNum_small _ (by omega)
    have hBody : RunsTo 2806
        { ops := v2FnOps_62, ip := 175, codeSep := cs,
          stack := H ++ (encodeScriptNum ybi :: leaf :: tailStk),
          altStack := altAcc, controlStack := .loop 174 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 197, codeSep := cs,
          stack := encodeBool (topNext.data.size == 0) :: (H ++ tailStk),
          altStack := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                      encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc,
          controlStack := .loop 174 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 2765 + (1 + (1 + (1 + 19 +
        (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) (by decide)
      apply rt_smallInt 15 hact1 (ip62 175 (by decide)) (by rw [op62_c6 3 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip62 176 (by decide)) (by rw [op62_c6 4 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hrm1
      apply rt_smallInt 15 hact1 (ip62 177 (by decide)) (by rw [op62_c6 5 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip62 178 (by decide)) (by rw [op62_c6 6 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hrm2
      apply rt_push (.direct 1) (ByteArray.mk #[0x66]) hcfg hact1 (ip62 179 (by decide)) (by rw [op62_c6 7 (by decide)]; rfl) (by decide) (by decide)
      have hFoldPair : foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi =
          (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)), (ybi ^ 64) % P) :=
        Prod.ext hres1Eq huEq
      apply rt_invoke (sout := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: (H ++ tailStk))
        cert_v2_fn102_FOLD_T0_BASE_K6 hact1 (ip62 180 (by decide)) (by rw [op62_c6 8 (by decide)]; rfl) hlk102 decode_v2FnBody_102
        ⟨hcfg, htbl, rfl, rfl, rfl, a0, a1, a2, a3, a4, a5, leaf, ybi, tailStk,
         ha0, ha1, ha2, ha3, ha4, ha5, hleafSz, hleafCan, hybiC, rfl,
         by exact congrArg (fun p => encodeScriptNum p.2 :: encodeScriptNum p.1 :: (H ++ tailStk)) hFoldPair.symm⟩
      apply rt_toAlt hact1 (ip62 181 (by decide)) (by rw [op62_c6 9 (by decide)]; rfl)
      apply rt_smallInt 4 hact1 (ip62 182 (by decide)) (by rw [op62_c6 10 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn4_UNPK_SK hact1 (ip62 183 (by decide)) (by rw [op62_c6 11 (by decide)]; rfl) hlk4 decode_v2FnBody_4
        ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, H ++ tailStk, hx0', hx1', hx2', rfl, rfl⟩
      rw [hf0, hf1, hf2]
      apply rt_fromAlt hact1 (ip62 184 (by decide)) (by rw [op62_c6 12 (by decide)]; rfl)
      apply rt_swap hact1 (ip62 185 (by decide)) (by rw [op62_c6 13 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip62 186 (by decide)) (by rw [op62_c6 14 (by decide)]; rfl)
      apply rt_swap hact1 (ip62 187 (by decide)) (by rw [op62_c6 15 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip62 188 (by decide)) (by rw [op62_c6 16 (by decide)]; rfl)
      apply rt_swap hact1 (ip62 189 (by decide)) (by rw [op62_c6 17 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip62 190 (by decide)) (by rw [op62_c6 18 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip62 191 (by decide)) (by rw [op62_c6 19 (by decide)]; rfl)
      apply rt_smallInt 14 hact1 (ip62 192 (by decide)) (by rw [op62_c6 20 (by decide)]; rfl)
      apply rt_pick hcfg hact1 (ip62 193 (by decide)) (by rw [op62_c6 21 (by decide)]; rfl) (fitsNum_small 14 (by decide)) hpick14
      apply rt_size hact1 (ip62 194 (by decide)) (by rw [op62_c6 22 (by decide)]; rfl)
      apply rt_nip hact1 (ip62 195 (by decide)) (by rw [op62_c6 23 (by decide)]; rfl)
      apply rt_not hcfg hact1 (ip62 196 (by decide)) (by rw [op62_c6 24 (by decide)]; rfl) htopFit
      rw [encodeNotInt_nat topNext.data.size]
      exact runsTo_refl _
    cases tl with
    | nil =>
      simp only [↓reduceIte] at htopProp
      have hbt : (topNext.data.size == 0) = true := by rw [htopProp]; rfl
      rw [hbt] at hBody
      have hExit := runsTo_until_exit
        { ops := v2FnOps_62, ip := 197, codeSep := cs,
          stack := encodeBool true :: (H ++ tailStk),
          altStack := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                      encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc,
          controlStack := .loop 174 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        174 ctrl (encodeBool true) _ rfl hact (ip62 197 (by decide)) (by rw [op62_c6 25 (by decide)]; rfl) rfl rfl rfl
      simpa [tailStk, encodePairsStk, encodeFoldedAlt, foldPairItem, f] using
        rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | cons p2 tl2 =>
      simp only [List.cons_ne_nil, ↓reduceIte] at htopProp
      have hbf : (topNext.data.size == 0) = false := by rw [beq_eq_false_iff_ne]; exact htopProp
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_62, ip := 197, codeSep := cs,
          stack := encodeBool false :: (H ++ tailStk),
          altStack := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                      encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc,
          controlStack := .loop 174 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        174 ctrl (encodeBool false) _ rfl hact (ip62 197 (by decide)) (by rw [op62_c6 25 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                       encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc)
        (List.cons_ne_nil p2 tl2) (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
      have hAltEq : encodeFoldedAlt ((p2 :: tl2).reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++
            (encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
             encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc) =
          encodeFoldedAlt (((leaf, ybi) :: p2 :: tl2).reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ altAcc := by
        have hEA : ∀ u v : List (Int × EF3), encodeFoldedAlt (u ++ v) = encodeFoldedAlt u ++ encodeFoldedAlt v := by
          intro u v; induction u with
          | nil => rfl
          | cons q qs ihu => rcases q with ⟨uq, fq⟩; simp [encodeFoldedAlt, ihu]
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hEA,
                   encodeFoldedAlt, foldPairItem, f, List.append_assoc, List.cons_append, List.nil_append]
      rw [hAltEq] at hRec
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem fn62_phase7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest alt : List ByteArray)
    (a0 a1 a2 a3 a4 a5 : EF3) (xs : List (ByteArray × Int))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (ha0 : a0.canonical) (ha1 : a1.canonical) (ha2 : a2.canonical)
    (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hne : xs ≠ [])
    (hvalid : ∀ p ∈ xs, p.1.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE p.1 (8 * j))) ∧ 0 < p.2 ∧ p.2 < P) :
    RunsTo (11 + 2807 * xs.length)
      { ops := v2FnOps_62, ip := 172, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (encodePairsStk xs ++ ByteArray.empty :: baseRest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 3
      { ops := v2FnOps_62, ip := 172, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (encodePairsStk xs ++ ByteArray.empty :: baseRest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 175, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (encodePairsStk xs ++ ByteArray.empty :: baseRest),
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := .loop 174 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_op1Negate hact (ip62 172 (by decide)) (by rw [op62_c6 0 (by decide)]; rfl)
    apply rt_toAlt hact (ip62 173 (by decide)) (by rw [op62_c6 1 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (ip62 174 (by decide)) (by rw [op62_c6 2 (by decide)]; rfl)
  have hLoop := fn62_loop5 tx idx cfg fn cs ctrl baseRest a0 a1 a2 a3 a4 a5 hcfg htbl hact
    ha0 ha1 ha2 ha3 ha4 ha5 xs (ByteArray.mk #[0x81] :: alt) hne hvalid
  have hPost : RunsTo 8
      { ops := v2FnOps_62, ip := 198, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (ByteArray.empty :: baseRest),
        altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
    unfold hoistedAlphas
    apply rt_2drop hact (ip62 198 (by decide)) (by rw [op62_c6 26 (by decide)]; rfl)
    apply rt_2drop hact (ip62 199 (by decide)) (by rw [op62_c6 27 (by decide)]; rfl)
    apply rt_2drop hact (ip62 200 (by decide)) (by rw [op62_c6 28 (by decide)]; rfl)
    apply rt_2drop hact (ip62 201 (by decide)) (by rw [op62_c6 29 (by decide)]; rfl)
    apply rt_2drop hact (ip62 202 (by decide)) (by rw [op62_c6 30 (by decide)]; rfl)
    apply rt_2drop hact (ip62 203 (by decide)) (by rw [op62_c6 31 (by decide)]; rfl)
    apply rt_2drop hact (ip62 204 (by decide)) (by rw [op62_c6 32 (by decide)]; rfl)
    apply rt_drop hact (ip62 205 (by decide)) (by rw [op62_c6 33 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 9: Phase 8 (`READ_HEAD_EVAL_SLICE`, `PACK_FP`, Loop 6 `FINAL_EVAL`, Loop 7 Drain, `OP_1`) -/

private theorem fn62_loop6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest alt : List ByteArray)
    (aFinal : List EF3)
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hLen : aFinal.length = 128) (hCan : ∀ c ∈ aFinal, c.canonical) :
    let coeffStk := aFinal.reverse.map (fun c => encodeScriptNum (pack17 c))
    ∀ (ys : List (Int × EF3)),
      ys ≠ [] →
      (∀ y ∈ ys, FpCanon y.1 ∧ y.2.canonical ∧
        let fe := finalEvalSpec aFinal y.1
        EF3.scale y.2 ((fe.2 * INV_64) % P) = fe.1) →
      RunsTo (1163 * ys.length)
        { ops := v2FnOps_62, ip := 211, codeSep := cs,
          stack := coeffStk ++ baseRest,
          altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 239, codeSep := cs,
          stack := coeffStk ++ baseRest,
          altStack := ByteArray.mk #[0x81] :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hact1 : executionIsActive (.loop 210 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk104 := v2FnLookup_of_hasTable htbl v2FnLookup_104
  have hlk22 := v2FnLookup_of_hasTable htbl v2FnLookup_22
  have hlk31 := v2FnLookup_of_hasTable htbl v2FnLookup_31
  have hinv64C : FpCanon INV_64 := by unfold FpCanon INV_64 P; decide
  let coeffStk := aFinal.reverse.map (fun c => encodeScriptNum (pack17 c))
  intro ys
  induction ys with
  | nil => intro hne; exact absurd rfl hne
  | cons y tl ih =>
    intro _ hvalid
    rcases y with ⟨u, f⟩
    have hy := hvalid (u, f) (List.mem_cons_self)
    rcases hy with ⟨huC, hfC, hEq⟩
    let e := (finalEvalSpec aFinal u).1
    let u127 := (finalEvalSpec aFinal u).2
    have hu127C : FpCanon u127 := fpCanon_of_emod (u ^ 127)
    have hmulFits := fitsNum_mul_canon u127 INV_64 hu127C hinv64C
    have htmod : Int.tmod (u127 * INV_64) P = (u127 * INV_64) % P :=
      tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hu127C.1 hinv64C.1) (by decide)
    let sc := (u127 * INV_64) % P
    have hscC : FpCanon sc := fpCanon_of_emod _
    let g := EF3.scale f sc
    have hgC : g.canonical := ef3_scale_canonical f sc
    have hg0 : g.c0 = e.c0 := congrArg EF3.c0 hEq
    have hg1 : g.c1 = e.c1 := congrArg EF3.c1 hEq
    have hg2 : g.c2 = e.c2 := congrArg EF3.c2 hEq
    have hPeek : ∃ (peekVal : Int), FitsNum peekVal ∧
        encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt =
          encodeScriptNum peekVal :: (encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt).tail ∧
        (if tl = [] then peekVal < 0 else 0 ≤ peekVal) := by
      cases tl with
      | nil =>
        refine ⟨-1, fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide), ?_, by decide⟩
        simp [encodeFoldedAlt, enc_neg1]
      | cons y2 tl2 =>
        have hy2 := hvalid y2 (List.mem_cons_of_mem _ (List.mem_cons_self))
        exact ⟨y2.1, fitsNum_canon hy2.1, rfl, by simp [hy2.1.1]⟩
    rcases hPeek with ⟨peekVal, hpeekFit, hpeekEq, hpeekSign⟩
    have hBody : RunsTo 1162
        { ops := v2FnOps_62, ip := 211, codeSep := cs,
          stack := coeffStk ++ baseRest,
          altStack := encodeScriptNum u :: encodeScriptNum f.c0 :: encodeScriptNum f.c1 :: encodeScriptNum f.c2 ::
                      (encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 238, codeSep := cs,
          stack := encodeBool (decide (peekVal < 0)) :: (coeffStk ++ baseRest),
          altStack := encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 1119 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1 +
        (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))) (by decide)
      apply rt_fromAlt hact1 (ip62 211 (by decide)) (by rw [op62_c7 5 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x68]) hcfg hact1 (ip62 212 (by decide)) (by rw [op62_c7 6 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn104_FINAL_EVAL hact1 (ip62 213 (by decide)) (by rw [op62_c7 7 (by decide)]; rfl) hlk104 decode_v2FnBody_104
        ⟨hcfg, htbl, rfl, rfl, rfl, aFinal, u, baseRest, hLen, hCan, huC, rfl, rfl⟩
      apply rt_fromAlt hact1 (ip62 214 (by decide)) (by rw [op62_c7 8 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip62 215 (by decide)) (by rw [op62_c7 9 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip62 216 (by decide)) (by rw [op62_c7 10 (by decide)]; rfl)
      apply rt_smallInt 6 hact1 (ip62 217 (by decide)) (by rw [op62_c7 11 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip62 218 (by decide)) (by rw [op62_c7 12 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00])
        hcfg hact1 (ip62 219 (by decide)) (by rw [op62_c7 13 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_inv64]
      apply rt_mul hcfg hact1 (ip62 220 (by decide)) (by rw [op62_c7 14 (by decide)]; rfl)
        (fitsNum_canon hu127C) (fitsNum_canon hinv64C) hmulFits
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact1 (ip62 221 (by decide)) (by rw [op62_c7 15 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn22_P_CONST hact1 (ip62 222 (by decide)) (by rw [op62_c7 16 (by decide)]; rfl) hlk22 decode_v2FnBody_22
        ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_mod hcfg hact1 (ip62 223 (by decide)) (by rw [op62_c7 17 (by decide)]; rfl)
        hmulFits fitsNum_P pGoldilocks_ne_zero (by rw [htmod]; exact fitsNum_canon hscC)
      rw [htmod]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact1 (ip62 224 (by decide)) (by rw [op62_c7 18 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn31_MULF hact1 (ip62 225 (by decide)) (by rw [op62_c7 19 (by decide)]; rfl) hlk31 decode_v2FnBody_31
        ⟨hcfg, rfl, rfl, rfl, f, sc, encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: (coeffStk ++ baseRest),
         hfC, hscC, rfl, rfl⟩
      apply rt_smallInt 3 hact1 (ip62 226 (by decide)) (by rw [op62_c7 20 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip62 227 (by decide)) (by rw [op62_c7 21 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_numEqVerify hcfg hact1 (ip62 228 (by decide)) (by rw [op62_c7 22 (by decide)]; rfl)
        (fitsNum_canon hgC.2.2) (by rw [← hg2]; exact fitsNum_canon hgC.2.2) hg2
      apply rt_rot hact1 (ip62 229 (by decide)) (by rw [op62_c7 23 (by decide)]; rfl)
      apply rt_numEqVerify hcfg hact1 (ip62 230 (by decide)) (by rw [op62_c7 24 (by decide)]; rfl)
        (fitsNum_canon hgC.2.1) (by rw [← hg1]; exact fitsNum_canon hgC.2.1) hg1
      apply rt_numEqVerify hcfg hact1 (ip62 231 (by decide)) (by rw [op62_c7 25 (by decide)]; rfl)
        (by rw [← hg0]; exact fitsNum_canon hgC.1) (fitsNum_canon hgC.1) hg0.symm
      rw [hpeekEq]
      apply rt_fromAlt hact1 (ip62 232 (by decide)) (by rw [op62_c7 26 (by decide)]; rfl)
      apply rt_dup hact1 (ip62 233 (by decide)) (by rw [op62_c7 27 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact1 (ip62 234 (by decide)) (by rw [op62_c7 28 (by decide)]; rfl) (by decide) (by decide)
      change RunsTo _ { ops := v2FnOps_62, ip := 235, codeSep := cs,
                        stack := encodeScriptNum 0 :: encodeScriptNum peekVal :: encodeScriptNum peekVal :: (coeffStk ++ baseRest),
                        altStack := (encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt).tail,
                        controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      apply rt_lt hcfg hact1 (ip62 235 (by decide)) (by rw [op62_c7 29 (by decide)]; rfl)
        hpeekFit (fitsNum_small 0 (by decide))
      apply rt_swap hact1 (ip62 236 (by decide)) (by rw [op62_c7 30 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip62 237 (by decide)) (by rw [op62_c7 31 (by decide)]; rfl)
      exact runsTo_refl _
    cases tl with
    | nil =>
      simp only [↓reduceIte] at hpeekSign
      have hbt : decide (peekVal < 0) = true := by simp [hpeekSign]
      rw [hbt] at hBody
      have hExit := runsTo_until_exit
        { ops := v2FnOps_62, ip := 238, codeSep := cs,
          stack := encodeBool true :: (coeffStk ++ baseRest),
          altStack := ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        210 ctrl (encodeBool true) _ rfl hact (ip62 238 (by decide)) (by rw [op62_c7 32 (by decide)]; rfl) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons y2 tl2 =>
      simp only [List.cons_ne_nil, ↓reduceIte] at hpeekSign
      have hbf : decide (peekVal < 0) = false := by simp; omega
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_62, ip := 238, codeSep := cs,
          stack := encodeBool false :: (coeffStk ++ baseRest),
          altStack := encodeFoldedAlt (y2 :: tl2) ++ ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        210 ctrl (encodeBool false) _ rfl hact (ip62 238 (by decide)) (by rw [op62_c7 32 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil y2 tl2) (fun z hz => hvalid z (List.mem_cons_of_mem _ hz))
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem fn62_loop7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true) :
    ∀ (sk : List ByteArray),
      sk ≠ [] → sk.length ≤ 1000 →
      RunsTo (4 * sk.length)
        { ops := v2FnOps_62, ip := 242, codeSep := cs,
          stack := sk, altStack := alt, controlStack := .loop 241 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 246, codeSep := cs,
          stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 241 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk
  induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _ hle
    have hBody : RunsTo 3
        { ops := v2FnOps_62, ip := 242, codeSep := cs,
          stack := a :: tl, altStack := alt, controlStack := .loop 241 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_62, ip := 245, codeSep := cs,
          stack := encodeBool (tl.length == 0) :: tl, altStack := alt,
          controlStack := .loop 241 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hact1 (ip62 242 (by decide)) (by rw [op62_c7 36 (by decide)]; rfl)
      apply rt_depth hact1 (ip62 243 (by decide)) (by rw [op62_c7 37 (by decide)]; rfl)
      apply rt_not hcfg hact1 (ip62 244 (by decide)) (by rw [op62_c7 38 (by decide)]; rfl)
        (fitsNum_small tl.length (by simp only [List.length_cons] at hle; omega))
      rw [encodeNotInt_nat tl.length]
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hExit := runsTo_until_exit
        { ops := v2FnOps_62, ip := 245, codeSep := cs,
          stack := encodeBool true :: [], altStack := alt,
          controlStack := .loop 241 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        241 ctrl (encodeBool true) [] rfl hact (ip62 245 (by decide)) (by rw [op62_c7 39 (by decide)]; rfl) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons b tl2 =>
      have hbf : ((b :: tl2).length == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_62, ip := 245, codeSep := cs,
          stack := encodeBool false :: b :: tl2, altStack := alt,
          controlStack := .loop 241 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        241 ctrl (encodeBool false) (b :: tl2) rfl hact (ip62 245 (by decide)) (by rw [op62_c7 39 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil b tl2) (by simp at hle ⊢; omega)
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem decodeEF3List_length (bs : ByteArray) (n : Nat) : (decodeEF3List bs n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [decodeEF3List, ih]

private theorem fn62_phase8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest alt : List ByteArray)
    (inp0 : TxInput) (ys : List (Int × EF3))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hbaseLen : baseRest.length = 4)
    (hin0 : tx.inputs[0]? = some inp0)
    (hge0 : 6332 ≤ inp0.unlockingBytecode.size) (hle0 : inp0.unlockingBytecode.size ≤ 10000)
    (haFinCan : ∀ c ∈ decodeEF3List (inp0.unlockingBytecode.extract 3260 6332) 128, c.canonical)
    (hne : ys ≠ [])
    (hvalid : ∀ y ∈ ys, FpCanon y.1 ∧ y.2.canonical ∧
      let fe := finalEvalSpec (decodeEF3List (inp0.unlockingBytecode.extract 3260 6332) 128) y.1
      EF3.scale y.2 ((fe.2 * INV_64) % P) = fe.1) :
    RunsTo (3392 + 1163 * ys.length)
      { ops := v2FnOps_62, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 247, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk70 := v2FnLookup_of_hasTable htbl v2FnLookup_70'
  have hlk103 := v2FnLookup_of_hasTable htbl v2FnLookup_103
  let fp := inp0.unlockingBytecode.extract 3260 6332
  let aFinal := decodeEF3List fp 128
  let coeffStk := aFinal.reverse.map (fun c => encodeScriptNum (pack17 c))
  have hfpSz : fp.size = 3072 := by rw [ba_size_extract inp0.unlockingBytecode 3260 6332 (by omega)]; omega
  have hpackEq : (packFpSpec fp).map encodeScriptNum = coeffStk := by
    rw [packFpSpec_eq_map_reverse fp, List.map_map]; rfl
  have hPre : RunsTo 2860
      { ops := v2FnOps_62, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 211, codeSep := cs,
        stack := coeffStk ++ baseRest,
        altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
        controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 8 + (1 + (1 + 2847 + 1)))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x46]) hcfg hact (ip62 206 (by decide)) (by rw [op62_c7 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn70_READ_HEAD_EVAL_SLICE hact (ip62 207 (by decide)) (by rw [op62_c7 1 (by decide)]; rfl) hlk70 decode_v2FnBody_70
      ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hge0, hle0, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x67]) hcfg hact (ip62 208 (by decide)) (by rw [op62_c7 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn103_PACK_FP hact (ip62 209 (by decide)) (by rw [op62_c7 3 (by decide)]; rfl) hlk103 decode_v2FnBody_103
      ⟨hcfg, htbl, rfl, rfl, rfl, fp, baseRest, hfpSz, rfl, by rw [hpackEq]⟩
    exact runsTo_begin _ rfl hact (ip62 210 (by decide)) (by rw [op62_c7 4 (by decide)]; rfl)
  have hLoop6 := fn62_loop6 tx idx cfg fn cs ctrl baseRest alt aFinal hcfg htbl hact
    (decodeEF3List_length fp 128) haFinCan ys hne hvalid
  have hMid : RunsTo 3
      { ops := v2FnOps_62, ip := 239, codeSep := cs,
        stack := coeffStk ++ baseRest,
        altStack := ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 242, codeSep := cs,
        stack := coeffStk ++ baseRest,
        altStack := alt,
        controlStack := .loop 241 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_fromAlt hact (ip62 239 (by decide)) (by rw [op62_c7 33 (by decide)]; rfl)
    apply rt_drop hact (ip62 240 (by decide)) (by rw [op62_c7 34 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (ip62 241 (by decide)) (by rw [op62_c7 35 (by decide)]; rfl)
  have hskLen : (coeffStk ++ baseRest).length = 132 := by
    simp [coeffStk, aFinal, decodeEF3List_length, hbaseLen]
  have hLoop7 := fn62_loop7 tx idx cfg fn cs ctrl alt hcfg hact (coeffStk ++ baseRest)
    (by intro h0; rw [h0] at hskLen; simp at hskLen) (by omega)
  rw [hskLen] at hLoop7
  have hPush1 := step1_smallInt
    { ops := v2FnOps_62, ip := 246, codeSep := cs,
      stack := [], altStack := alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    1 rfl hact (ip62 246 (by decide)) (by rw [op62_c7 40 (by decide)]; rfl)
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hLoop6) hMid) hLoop7) hPush1)

/-! ## Section 10: Main Theorem `cert_v2_fn62_ROLE_T0` -/

private theorem roleT0Pairs_length (qShard leaves : ByteArray) (off k : Nat) :
    (roleT0Pairs qShard leaves off k).length = k := by
  induction k generalizing off with
  | zero => rfl
  | succ k' ih => simp [roleT0Pairs, ih]

private theorem roleT0Pairs_mem_iff (qShard leaves : ByteArray) :
    ∀ (k off : Nat) (p : ByteArray × Int),
      p ∈ roleT0Pairs qShard leaves off k ↔
      ∃ i : Nat, i < k ∧
        p = (leaves.extract (528 * (off + i)) (528 * (off + i) + 512),
             (W25_INV ^ readU32LE qShard (4 * (off + i))) % P)
  | 0, _, _ => by simp [roleT0Pairs]
  | k' + 1, off, p => by
    simp only [roleT0Pairs, List.mem_cons, roleT0Pairs_mem_iff qShard leaves k' (off + 1) p]
    constructor
    · intro h
      rcases h with rfl | ⟨i, hi, hp⟩
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨i + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp⟩
    · intro ⟨i, hi, hp⟩
      cases i with
      | zero => left; simpa using hp
      | succ i' =>
        right
        exact ⟨i', by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hp⟩

private theorem roleT0_fe_congr {p1 p2 : EF3 × Int} {f1 f2 : EF3}
    (h : EF3.scale f1 ((p1.2 * INV_64) % P) = p1.1)
    (hp : p1 = p2) (hf : f1 = f2) :
    EF3.scale f2 ((p2.2 * INV_64) % P) = p2.1 := by
  subst hp; subst hf; exact h

/-- **Certified `v2FnBody_62` (`ROLE_T0`, 300 B, 247 ops, 7 loops, 2 branches):**
    Full dual-shard Tree-0 verifier for Inputs 2 & 3 of `whir-m1-d13-v2`.
    Composes all 15 certified callees (`fn 4, 5, 7, 22, 23, 31, 47, 70, 86, 97, 98, 99, 102, 103, 104`)
    to prove that whenever `RoleT0Valid tx idx pad sibs leaves` holds, `v2FnBody_62` runs to
    completion in `roleT0CostOf tx idx sibs leaves` CashVM steps with output stack `[encodeScriptNum 1]`
    and unmodified `altStack` and `fnTable`! -/
theorem cert_v2_fn62_ROLE_T0 :
    FnSpec v2FnOps_62 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (pad sibs leaves : ByteArray),
        RoleT0Valid tx idx pad sibs leaves ∧
        cost = roleT0CostOf tx idx sibs leaves ∧
        sin = [pad, sibs, leaves] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, pad, sibs, leaves, hvalid, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hsin; subst hsout
  rcases hvalid with ⟨hidx, hsibLe, hpad, inp0, hin0, hge0, hle0, htag, hszEq, hshGe, hqGe, hqFit,
    hmPos, hlSz, hmerkle, ha0, ha1, ha2, ha3, ha4, ha5, haFinCan, hqueries⟩
  let shared := inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size
  let qCount := decodeNatLE (shared.extract 776 777).data.toList
  let qAll := shared.extract 777 (777 + 4 * qCount)
  let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
  let m := if idx = 2 then 9 else qCount - 9
  have hshGe' : 777 ≤ shared.size := hshGe
  have hqGe' : 9 ≤ qCount := hqGe
  have hqFit' : 777 + 4 * qCount ≤ shared.size := hqFit
  have hmPos' : 0 < m := hmPos
  have hlSz' : leaves.size = 528 * m := hlSz
  have hcostEq : roleT0CostOf tx idx sibs leaves = roleT0Cost qShard leaves sibs m := by
    unfold roleT0CostOf; rw [hin0]
  rw [hcostEq] at hcost; subst hcost
  have hqByteSz : (shared.extract 776 777).size = 1 := by
    rw [ba_size_extract shared 776 777 (by decide), Nat.min_eq_left hshGe']
  have hqCountLt : qCount < 256 := by
    have h := decodeNatLE_lt_256_pow (shared.extract 776 777).data.toList
    have hlen : (shared.extract 776 777).data.toList.length = 1 := hqByteSz
    rw [hlen] at h; simpa [qCount] using h
  have hmLt : m < 256 := by dsimp [m]; split <;> omega
  have hqAllSz : qAll.size = 4 * qCount := by
    rw [ba_size_extract shared 777 (777 + 4 * qCount) (Nat.le_add_right 777 _), Nat.min_eq_left hqFit', Nat.add_sub_cancel_left]
  have hqSz : qShard.size = 4 * m := by
    by_cases h2 : idx = 2
    · have hqS : qShard = qAll.extract 0 36 := by simp [qShard, h2]
      have hmE : m = 9 := by simp [m, h2]
      rw [hqS, hmE, ba_size_extract qAll 0 36 (by decide), Nat.min_eq_left (by rw [hqAllSz]; exact Nat.mul_le_mul_left 4 hqGe')]
    · have hqS : qShard = qAll.extract 36 (4 * qCount) := by simp [qShard, h2]
      have hmE : m = qCount - 9 := by simp [m, h2]
      rw [hqS, hmE, ba_size_extract qAll 36 (4 * qCount) (Nat.mul_le_mul_left 4 hqGe'), Nat.min_eq_left (by rw [hqAllSz]; exact Nat.le_refl _), Nat.mul_sub_left_distrib]
  have hqLt20 : ∀ i : Nat, i < m → readU32LE qShard (4 * i) < 2 ^ 20 := by
    intro i hi
    have hmem := roleT0MerkleLeaves_mem qShard leaves m 0 i hi
    simp only [Nat.zero_add] at hmem
    have h19 := (hmerkle.2.2.2.2.1 _ hmem).1
    have hpow : (2 : Nat) ^ 19 < 2 ^ 20 := by decide
    omega
  let xs := roleT0Pairs qShard leaves 0 m
  have hxsLen : xs.length = m := roleT0Pairs_length qShard leaves 0 m
  have hxsNe : xs ≠ [] := by intro h0; rw [h0] at hxsLen; simp at hxsLen; omega
  have hxsValid : ∀ p ∈ xs, p.1.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE p.1 (8 * j))) ∧ 0 < p.2 ∧ p.2 < P := by
    intro p hp
    rcases (roleT0Pairs_mem_iff qShard leaves m 0 p).mp hp with ⟨i, hi, rfl⟩
    simp only [Nat.zero_add]
    refine ⟨by rw [ba_size_extract leaves (528 * i) (528 * i + 512) (by omega)]; omega,
            (hqueries i hi).1, w25Inv_pow_mod_pos _, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  let a0 := roleT0Alpha shared 0; let a1 := roleT0Alpha shared 1
  let a2 := roleT0Alpha shared 2; let a3 := roleT0Alpha shared 3
  let a4 := roleT0Alpha shared 4; let a5 := roleT0Alpha shared 5
  let ys := xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)
  have hysLen : ys.length = m := by simp [ys, hxsLen]
  have hysNe : ys ≠ [] := by intro h0; rw [h0] at hysLen; simp at hysLen; omega
  have hysValid : ∀ y ∈ ys, FpCanon y.1 ∧ y.2.canonical ∧
      let fe := finalEvalSpec (decodeEF3List (inp0.unlockingBytecode.extract 3260 6332) 128) y.1
      EF3.scale y.2 ((fe.2 * INV_64) % P) = fe.1 := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨p, hpRev, rfl⟩
    have hp := List.mem_reverse.mp hpRev
    rcases (roleT0Pairs_mem_iff qShard leaves m 0 p).mp hp with ⟨i, hi, rfl⟩
    simp only [Nat.zero_add, foldPairItem, w25Inv_pow64_eq]
    have hleafSz : (leaves.extract (528 * i) (528 * i + 512)).size = 512 := by
      rw [ba_size_extract leaves (528 * i) (528 * i + 512) (by omega)]; omega
    have hqi := hqueries i hi
    have hfoldCan : (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 (leaves.extract (528 * i) (528 * i + 512))
        ((W25_INV ^ readU32LE qShard (4 * i)) % P)).canonical := by
      rw [← unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 _ _ ha2 ha3 ha4 ha5 hleafSz hqi.1]
      unfold unpack17
      exact ⟨fpCanon_of_emod _, fpCanon_of_emod _, fpCanon_of_emod _⟩
    exact ⟨fpCanon_of_emod _, hfoldCan,
      roleT0_fe_congr hqi.2
        (by dsimp only [shared, qCount, qAll, qShard])
        (by dsimp only [shared, qCount, qAll, qShard, a0, a1, a2, a3, a4, a5])⟩
  have hP1 := fn62_phase1 tx idx cfg fnOut cs ctrl altOut pad sibs leaves hcfg hact hidx hsibLe hpad
  have hP2 := fn62_phase2 tx idx cfg fnOut cs ctrl altOut sibs leaves inp0 hcfg htbl hact hidx
    hin0 hge0 hle0 htag hszEq hshGe' hqGe' hqFit' hmPos'
  have hP3 := fn62_phase3 tx idx cfg fnOut cs ctrl altOut qShard shared sibs leaves m hcfg htbl hact
    hmPos' hmLt hqSz hlSz' (by omega) hmerkle
  have hP4 := fn62_phase4 tx idx cfg fnOut cs ctrl altOut qShard shared sibs leaves m hcfg htbl hact
    hmPos' hmLt hqSz (by omega) hqLt20
  have hP5 := fn62_phase5 tx idx cfg fnOut cs ctrl altOut qShard shared sibs leaves m hcfg hact
    hmPos' hmLt hlSz'
  have hP6 := fn62_phase6 tx idx cfg fnOut cs ctrl
    (encodePairsStk xs ++ ByteArray.empty :: qShard :: shared :: sibs :: leaves :: []) altOut
    shared hcfg htbl hact (by omega) ha0 ha1 ha2 ha3 ha4 ha5
  have hP7 := fn62_phase7 tx idx cfg fnOut cs ctrl [qShard, shared, sibs, leaves] altOut
    a0 a1 a2 a3 a4 a5 xs hcfg htbl hact ha0 ha1 ha2 ha3 ha4 ha5 hxsNe hxsValid
  rw [hxsLen] at hP7
  have hP8 := fn62_phase8 tx idx cfg fnOut cs ctrl [qShard, shared, sibs, leaves] altOut
    inp0 ys hcfg htbl hact rfl hin0 (by omega) hle0 haFinCan hysNe hysValid
  rw [hysLen] at hP8
  have h1234 := runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4
  have h5678 := runsTo_trans (runsTo_trans (runsTo_trans hP5 hP6) hP7) hP8
  rw [v2FnOps_62_size]
  exact rt_cast_cost (by unfold roleT0Cost; omega) (runsTo_trans h1234 h5678)

end CashVM.WhirD13V2Cert
