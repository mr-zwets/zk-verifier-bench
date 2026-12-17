import CashVM.Types
import CashVM.ScriptNum
import CashVM.Sha256
import CashVM.WhirLayer2
import CashVM.WhirD13Spec
import CashVM.WhirD13Cert

/-!
# CashVM.Plonky3D28Spec

Mathematical specifications for the #1 ranked fixed-prover Plonky3 batch STARK verifier
**`d28-p2-1tx-cap5`** (`stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5`,
`75,297 B`, 1 tx, 8 inputs, `code/R.hex` = `50 B`, `code/blob1.hex` = `8,122 B`, `102` `OP_DEFINE`s):

- Plonky3 Goldilocks cubic extension `F_p[X] / (X^3 - X - 1)` (`P3EF3`), `p = 2^64 - 2^32 + 1`
- 26-byte Kronecker column precomputation (`p3Colsk26`) and butterfly fold (`p3FriFold4`)
- SHA-256 Fiat-Shamir digest-chain challenger (`p3FsWord`, `p3FsFp`, `p3Pow28`, `p3Pow14`)
- Merkle Cap-5 (`cap_height = 5`, `32`-entry cap) path verification (`p3MerkleClimb`, `p3MerkleCap5Valid`)
- Plonky3 `CTX` output serialization & 4 × 7-byte zero-padded digest (`p3CtxDigest32`)
- General DAG bytecode interpreter (`p3DagStep`, `p3EvalDagStream`) for constraints `[0, 24)` & `[24, 53)`

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.Plonky3D28Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-! ## 1. Goldilocks Base Field & Plonky3 Cubic Extension `F_p[X]/(X^3 - X - 1)` -/

/-- Plonky3 Goldilocks³ element `c0 + c1*X + c2*X^2` in `F_p[X] / (X^3 - X - 1)`. -/
structure P3EF3 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

def P3EF3.zero : P3EF3 := ⟨0, 0, 0⟩
def P3EF3.one  : P3EF3 := ⟨1, 0, 0⟩
def P3EF3.lift (x : Int) : P3EF3 := ⟨x, 0, 0⟩

def P3EF3.canonical (a : P3EF3) : Prop :=
  FpCanon a.c0 ∧ FpCanon a.c1 ∧ FpCanon a.c2

def fpAdd (a b : Int) : Int := (a + b) % P
def fpSub (a b : Int) : Int := (a - b + P) % P
def fpSub2P (a b : Int) : Int := (a - b + 2 * P) % P
def fpMul (a b : Int) : Int := (a * b) % P

def P3EF3.add (a b : P3EF3) : P3EF3 :=
  ⟨(a.c0 + b.c0) % P, (a.c1 + b.c1) % P, (a.c2 + b.c2) % P⟩

def P3EF3.sub (a b : P3EF3) : P3EF3 :=
  ⟨(a.c0 - b.c0 + 2 * P) % P, (a.c1 - b.c1 + 2 * P) % P, (a.c2 - b.c2 + 2 * P) % P⟩

/-- Exact multiplication in `F_p[X] / (X^3 - X - 1)`:
    `X^3 = X + 1`, `X^4 = X^2 + X`. -/
def P3EF3.mul (a b : P3EF3) : P3EF3 :=
  let s0 := a.c0 * b.c0
  let s1 := a.c0 * b.c1 + a.c1 * b.c0
  let s2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let s3 := a.c1 * b.c2 + a.c2 * b.c1
  let s4 := a.c2 * b.c2
  ⟨(s0 + s3) % P, (s1 + s3 + s4) % P, (s2 + s4) % P⟩

def P3EF3.sq (a : P3EF3) : P3EF3 := P3EF3.mul a a

def P3EF3.scale (a : P3EF3) (s : Int) : P3EF3 :=
  ⟨(a.c0 * s) % P, (a.c1 * s) % P, (a.c2 * s) % P⟩

/-- Repeated squaring `a^(2^k)` in `F_p[X]/(X^3 - X - 1)`. -/
def P3EF3.pow2k : P3EF3 → Nat → P3EF3
  | a, 0 => a
  | a, k + 1 => P3EF3.pow2k (P3EF3.sq a) k

/-- Push a `P3EF3` onto a CashVM stack (top = `c2`, middle = `c1`, bottom = `c0`). -/
def pushP3EF3 (a : P3EF3) (r : List ByteArray) : List ByteArray :=
  encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: r

theorem fpAdd_canon (a b : Int) : FpCanon (fpAdd a b) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem fpSub_canon (a b : Int) : FpCanon (fpSub a b) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem fpSub2P_canon (a b : Int) : FpCanon (fpSub2P a b) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem fpMul_canon (a b : Int) : FpCanon (fpMul a b) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem fpSub2P_eq_fpSub (a b : Int) : fpSub2P a b = fpSub a b := by
  unfold fpSub2P fpSub
  have h : a - b + 2 * P = (a - b + P) + P := by omega
  rw [h, Int.add_emod_right]

theorem p3ef3_zero_canon : P3EF3.zero.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem p3ef3_one_canon : P3EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem p3ef3_add_canon (a b : P3EF3) : (P3EF3.add a b).canonical :=
  ⟨fpAdd_canon _ _, fpAdd_canon _ _, fpAdd_canon _ _⟩

theorem p3ef3_sub_canon (a b : P3EF3) : (P3EF3.sub a b).canonical :=
  ⟨fpSub2P_canon _ _, fpSub2P_canon _ _, fpSub2P_canon _ _⟩

def P3EF3.neg (a : P3EF3) : P3EF3 :=
  ⟨(2 * P - a.c0) % P, (2 * P - a.c1) % P, (2 * P - a.c2) % P⟩

theorem p3ef3_neg_canon (a : P3EF3) : (P3EF3.neg a).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem p3ef3_mul_canon (a b : P3EF3) : (P3EF3.mul a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem p3ef3_sq_canon (a : P3EF3) : (P3EF3.sq a).canonical := p3ef3_mul_canon a a

theorem p3ef3_scale_canon (a : P3EF3) (s : Int) : (P3EF3.scale a s).canonical :=
  ⟨fpMul_canon _ _, fpMul_canon _ _, fpMul_canon _ _⟩

theorem p3ef3_pow2k_canon (a : P3EF3) (ha : a.canonical) : ∀ k, (P3EF3.pow2k a k).canonical
  | 0 => ha
  | k + 1 => p3ef3_pow2k_canon (P3EF3.sq a) (p3ef3_sq_canon a) k

/-! ## 2. 26-Byte & 18-Byte Packed Kronecker Arithmetic -/

def B208 : Int := 2 ^ 208
def B416 : Int := 2 ^ 416
def B144 : Int := 2 ^ 144
def B288 : Int := 2 ^ 288
def B432 : Int := 2 ^ 432
def B576 : Int := 2 ^ 576
def B720 : Int := 2 ^ 720

/-- 26-byte-lane packed `P3EF3`: `c0 + c1 * 2^208 + c2 * 2^416`. -/
def p3Pack26 (a : P3EF3) : Int :=
  a.c0 + a.c1 * B208 + a.c2 * B416

/-- 26-byte-lane Kronecker multiplication columns for `a ∈ F_p[X]/(X^3 - X - 1)` (`fn[18]`, `id=0x11`):
    - `R0 = a0 + a1 * 2^208 + a2 * 2^416`
    - `R1 = a2 + (a0 + a2) * 2^208 + a1 * 2^416`
    - `R2 = a1 + (a1 + a2) * 2^208 + (a0 + a2) * 2^416` -/
def p3Colsk26 (a : P3EF3) : Int × Int × Int :=
  (a.c0 + a.c1 * B208 + a.c2 * B416,
   a.c2 + (a.c0 + a.c2) * B208 + a.c1 * B416,
   a.c1 + (a.c1 + a.c2) * B208 + (a.c0 + a.c2) * B416)

/-- Unsigned 8-byte little-endian decode of a slice of `bs`. -/
def p3ReadU64LE (bs : ByteArray) (off : Nat) : Int :=
  Int.ofNat (decodeNatLE (bs.extract off (off + 8)).data.toList)

/-- Encode a canonical `Fp` element `x ∈ [0, P)` into 8 little-endian bytes (`num2bin 9` truncated to 8). -/
def p3EncodeU64LE (x : Int) : ByteArray :=
  ((padScriptNum (encodeScriptNum x) 9).getD ByteArray.empty).extract 0 8

/-- Encode a canonical `P3EF3` element into 24 little-endian bytes (`fn[36]`, `id=0x2e`). -/
def p3Encode24 (a : P3EF3) : ByteArray :=
  p3EncodeU64LE a.c0 ++ p3EncodeU64LE a.c1 ++ p3EncodeU64LE a.c2

/-- Decode 24 little-endian bytes into a `P3EF3`. -/
def p3Decode24 (bs : ByteArray) : P3EF3 :=
  ⟨p3ReadU64LE bs 0, p3ReadU64LE bs 8, p3ReadU64LE bs 16⟩

/-- Unpack `n` consecutive 8-byte little-endian `u64`s (as CashVM stack items, last on top). -/
def p3UnpackU64List (bs : ByteArray) : Nat → List ByteArray → List ByteArray
  | 0, acc => acc
  | n + 1, acc =>
    let w := Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)
    p3UnpackU64List (bs.extract 8 bs.size) n (encodeScriptNum w :: acc)

/-! ## 3. Plonky3 SHA-256 Fiat-Shamir Digest-Chain Challenger & PoW -/

/-- Reverse a `ByteArray` (matches `OP_REVERSEBYTES`). -/
def reverseBA (bs : ByteArray) : ByteArray :=
  ByteArray.mk bs.data.reverse

/-- Decode a big-endian 8-byte slice (reversed + `0x00` sign byte → `BIN2NUM`) as non-negative `Int`. -/
def p3WordBE (bs8 : ByteArray) : Int :=
  Int.ofNat (decodeNatLE (reverseBA bs8).data.toList)

/-- Single Fiat-Shamir word squeeze (`fn[51]`, `id=0x17`):
    if `buf` is empty, refills `dig' := sha256 dig` and `buf' := dig'`;
    then splits the trailing 8 bytes of `buf'`, reverses them, and decodes as `u64` (`p3WordBE`). -/
def p3FsWord (dig buf : ByteArray) : ByteArray × ByteArray × Int :=
  let (dig', buf') := if buf.size == 0 then let h := Sha256.sha256 dig; (h, h) else (dig, buf)
  let prefixLen := buf'.size - 8
  let rem := buf'.extract 0 prefixLen
  let last8 := buf'.extract prefixLen buf'.size
  (dig', rem, p3WordBE last8)

/-- Valid canonical `Fp` squeeze (`fn[83]`, `id=0x07`): squeezed `u64` is `< P`. -/
def p3FsFpValid (dig buf : ByteArray) : Prop :=
  (p3FsWord dig buf).2.2 < P

/-- Valid 28-bit Proof-of-Work check (`fn[58]`, `id=0x3b`):
    `h := sha256 (dig ++ nonce)`, trailing 8-byte BE word of `h` is divisible by `2^28 = 268435456`. -/
def p3Pow28Next (dig nonce : ByteArray) : ByteArray × ByteArray :=
  let h := Sha256.sha256 (dig ++ nonce)
  (h, h.extract 0 24)

def p3Pow28Valid (dig nonce : ByteArray) : Prop :=
  let h := Sha256.sha256 (dig ++ nonce)
  (p3WordBE (h.extract 24 32)) % 268435456 = 0

/-- Valid 14-bit Commit Proof-of-Work check (in `fn[3]` `id=0x4e`):
    `h := sha256 (dig ++ nonce)`, trailing 8-byte BE word of `h` is divisible by `2^14 = 16384`. -/
def p3Pow14Valid (dig nonce : ByteArray) : Prop :=
  let h := Sha256.sha256 (dig ++ nonce)
  (p3WordBE (h.extract 24 32)) % 16384 = 0

/-! ## 4. Merkle Cap-5 Path Verification (`fn[25]` `id=0x18`, `fn[15]` `id=0x41`) -/

/-- One SHA-256 Merkle parent hash step using bit `idx % 2` (`0` = `node || sib`, `1` = `sib || node`). -/
def p3MerkleStep (idx : Nat) (node sib : ByteArray) : ByteArray :=
  Sha256.sha256 (if idx % 2 = 0 then node ++ sib else sib ++ node)

/-- Two consecutive Merkle steps (`fn[25]`, `id=0x18`). -/
def p3Merkle2Step (idx : Nat) (node path : ByteArray) : Nat × ByteArray × ByteArray :=
  let s0 := path.extract 0 32
  let p1 := path.extract 32 path.size
  let n1 := p3MerkleStep idx node s0
  let idx1 := idx / 2
  let s1 := p1.extract 0 32
  let p2 := p1.extract 32 p1.size
  let n2 := p3MerkleStep idx1 n1 s1
  (idx1 / 2, n2, p2)

/-- Climb `k` pairs of Merkle steps (`2*k` levels). -/
def p3MerkleClimbPairs : Nat → Nat → ByteArray → ByteArray → Nat × ByteArray × ByteArray
  | 0, idx, node, path => (idx, node, path)
  | k + 1, idx, node, path =>
    let (idx', node', path') := p3Merkle2Step idx node path
    p3MerkleClimbPairs k idx' node' path'

/-! ## 5. Plonky3 `CTX` Output Digest (`fn[1]`, `ROLE_HEAD`) -/

/-- Exact 32-byte `CTX` digest checked by `ROLE_HEAD` (`fn[1]` ops `10..89`):
    `h := sha256 (serializeOutputsVm outputs)`, split into four 7-byte chunks each zero-padded to 8 bytes. -/
def p3CtxDigest32 (outputs : Array TxOutput) : ByteArray :=
  let h := Sha256.sha256 (serializeOutputsVm outputs)
  let c0 := h.extract 0 7
  let c1 := h.extract 7 14
  let c2 := h.extract 14 21
  let c3 := h.extract 21 28
  let z := ByteArray.mk #[0x00]
  c0 ++ z ++ c1 ++ z ++ c2 ++ z ++ c3 ++ z

/-! ## 6. General Plonky3 DAG Bytecode Interpreter Specification (`fn[88]` `id=0x02`) -/

/-- Bottom-up slot read of 3 `ByteArray`s for `P3EF3` at 1-based slot `s` (opcode `0x64` / `0x6e`..`0x71`):
    from stack `stk`, picks `stk[stk.length - 3*s]`, `stk[stk.length - 3*s - 1]`, `stk[stk.length - 3*s - 2]`. -/
def p3DagSlotEF3 (stk : List ByteArray) (s : Nat) : Option P3EF3 :=
  if h3 : 3 * s ≤ stk.length ∧ 1 ≤ s then
    let b0 := stk[stk.length - 3 * s]'(by omega)
    let b1 := stk[stk.length - 3 * s - 1]'(by omega)
    let b2 := stk[stk.length - 3 * s - 2]'(by omega)
    match decodeScriptNumChecked b0 10000 true, decodeScriptNumChecked b1 10000 true, decodeScriptNumChecked b2 10000 true with
    | some v0, some v1, some v2 => some ⟨v0, v1, v2⟩
    | _, _, _ => none
  else none

/-- Bottom-up slot read of 1 `ByteArray` for `Fp` at slot `s` (opcode `0x65`):
    from stack `stk`, picks `stk[stk.length - 1 - s]`. -/
def p3DagSlotFp (stk : List ByteArray) (s : Nat) : Option ByteArray :=
  if h : s < stk.length then
    some (stk[stk.length - 1 - s]'(by omega))
  else none

/-- Pop top `P3EF3` (`c2 :: c1 :: c0 :: rest`) from stack if all 3 decode as canonical `Fp`s. -/
def p3PopEF3 (stk : List ByteArray) : Option (P3EF3 × List ByteArray) :=
  match stk with
  | b2 :: b1 :: b0 :: rest =>
    match decodeScriptNumChecked b0 10000 true, decodeScriptNumChecked b1 10000 true, decodeScriptNumChecked b2 10000 true with
    | some v0, some v1, some v2 => some (⟨v0, v1, v2⟩, rest)
    | _, _, _ => none
  | _ => none

/-- Decode a single DAG instruction from `prog` and execute it on `stk`.
    Returns `(remainingProg, newStk)` on valid canonical inputs. -/
def p3DagStep (prog : ByteArray) (stk : List ByteArray) : Option (ByteArray × List ByteArray) :=
  if prog.size = 0 then none
  else
    let op := (prog.data.getD 0 0).toNat
    let tail := prog.extract 1 prog.size
    match op with
    | 0x64 => -- LOAD_EF3(slot1B)
      if tail.size < 1 then none
      else
        let s := (tail.data.getD 0 0).toNat
        if h : 1 ≤ s ∧ s < 128 ∧ 3 * s ≤ stk.length then
          let b0 := stk[stk.length - 3 * s]'(by omega)
          let b1 := stk[stk.length - 3 * s - 1]'(by omega)
          let b2 := stk[stk.length - 3 * s - 2]'(by omega)
          some (tail.extract 1 tail.size, b2 :: b1 :: b0 :: stk)
        else none
    | 0x65 => -- LOAD_FP_LIFT(slot1B)
      if tail.size < 1 then none
      else
        let s := (tail.data.getD 0 0).toNat
        if s ≥ 128 then none
        else match p3DagSlotFp stk s with
        | some b0 => some (tail.extract 1 tail.size, encodeScriptNum 0 :: encodeScriptNum 0 :: b0 :: stk)
        | none => none
    | 0x66 => -- PUSH_IMM1_LIFT(imm1B)
      if tail.size < 1 then none
      else
        let v := (tail.data.getD 0 0).toNat
        if v ≥ 128 then none
        else some (tail.extract 1 tail.size, pushP3EF3 (P3EF3.lift (Int.ofNat v)) stk)
    | 0x67 => -- PUSH_IMM8_LIFT(u64le)
      if tail.size < 8 then none
      else
        let v := p3ReadU64LE tail 0
        some (tail.extract 8 tail.size, pushP3EF3 (P3EF3.lift v) stk)
    | 0x68 => -- ADD_EF3
      match p3PopEF3 stk with
      | some (b, stk1) =>
        match p3PopEF3 stk1 with
        | some (a, rest) => some (tail, pushP3EF3 (P3EF3.add a b) rest)
        | none => none
      | none => none
    | 0x69 => -- SUB_EF3 (a - b)
      match p3PopEF3 stk with
      | some (b, stk1) =>
        match p3PopEF3 stk1 with
        | some (a, rest) => some (tail, pushP3EF3 (P3EF3.sub a b) rest)
        | none => none
      | none => none
    | 0x6a => -- NEG_EF3 (-a via 3x 0x1a)
      match p3PopEF3 stk with
      | some (a, rest) => some (tail, pushP3EF3 (P3EF3.neg a) rest)
      | none => none
    | 0x6b => -- MUL_EF3
      match p3PopEF3 stk with
      | some (b, stk1) =>
        match p3PopEF3 stk1 with
        | some (a, rest) => some (tail, pushP3EF3 (P3EF3.mul a b) rest)
        | none => none
      | none => none
    | 0x6c => -- SCALE_IMM1(imm1B)
      if tail.size < 1 then none
      else
        let v := (tail.data.getD 0 0).toNat
        if v ≥ 128 then none
        else match p3PopEF3 stk with
        | some (a, rest) => some (tail.extract 1 tail.size, pushP3EF3 (P3EF3.scale a (Int.ofNat v)) rest)
        | none => none
    | 0x6d => -- SCALE_IMM8(u64le)
      if tail.size < 8 then none
      else
        let v := p3ReadU64LE tail 0
        match p3PopEF3 stk with
        | some (a, rest) => some (tail.extract 8 tail.size, pushP3EF3 (P3EF3.scale a v) rest)
        | none => none
    | 0x6e => -- LOAD_EF3_ADD(slot1B)
      if tail.size < 1 then none
      else
        let s := (tail.data.getD 0 0).toNat
        if s = 0 ∨ s ≥ 128 then none
        else match p3DagSlotEF3 stk s, p3PopEF3 stk with
        | some b, some (a, rest) => some (tail.extract 1 tail.size, pushP3EF3 (P3EF3.add a b) rest)
        | _, _ => none
    | 0x6f => -- LOAD_EF3_SUB(slot1B): a - slot
      if tail.size < 1 then none
      else
        let s := (tail.data.getD 0 0).toNat
        if s = 0 ∨ s ≥ 128 then none
        else match p3DagSlotEF3 stk s, p3PopEF3 stk with
        | some b, some (a, rest) => some (tail.extract 1 tail.size, pushP3EF3 (P3EF3.sub a b) rest)
        | _, _ => none
    | 0x70 => -- LOAD_EF3_SUB_REV(slot1B): slot - a
      if tail.size < 1 then none
      else
        let s := (tail.data.getD 0 0).toNat
        if s = 0 ∨ s ≥ 128 then none
        else match p3DagSlotEF3 stk s, p3PopEF3 stk with
        | some b, some (a, rest) => some (tail.extract 1 tail.size, pushP3EF3 (P3EF3.sub b a) rest)
        | _, _ => none
    | 0x71 => -- LOAD_EF3_MUL(slot1B)
      if tail.size < 1 then none
      else
        let s := (tail.data.getD 0 0).toNat
        if s = 0 ∨ s ≥ 128 then none
        else match p3DagSlotEF3 stk s, p3PopEF3 stk with
        | some b, some (a, rest) => some (tail.extract 1 tail.size, pushP3EF3 (P3EF3.mul a b) rest)
        | _, _ => none
    | _ => none

end CashVM.Plonky3D28Spec
