import Air.Goldilocks

/-!
# Air.Blake3

Zero-dependency Lean 4 reference specification of unmodified single-chunk **BLAKE3** compression
and the normative **`private-spend-blake3/M2`** relation (`stark/statements/private-spend-blake3/SPEC.md`):

- Exact unmodified official BLAKE3 constants (`BLAKE3_IV`, `MSG_PERM`, `G_INDICES`, `MSG_SCHED`,
  and domain flags `FLAG_CM = 0x2B`, `FLAG_NF = 0x4B`, `FLAG_NODE = 0x0B`).
- Exact 32-bit quarter-round `blake3G` with rotations `(16, 12, 8, 7)` and 7-round compression
  `blake3Compress` with output feedforward `v[i] XOR v[i + 8]`.
- Pure-kernel verification (`decide`) of two official BLAKE3 test vectors:
  1. Empty input (`0` bytes, `flags = 0x0B`): `af1349b9...41f3262`
  2. Standard 64-byte ramp `[0, 1, ..., 63]` (`blockLen = 64`, `flags = 0x0B`):
     `4eed7141...f2511b98` (exercises all 16 non-zero message words & all 7 `MSG_PERM` rounds).
- Epoch-by-epoch decomposition (`blake3EpochState`, `0..14`) proved identically equal to
  `blake3Compress`, ready for the Layer-3 AIR soundness & completeness proofs in
  `Air.PrivateSpendM2V2`.
- Normative `M2Relation` and `M2Valid` predicates plus hardcoded `ROOT_T0` from `tree.json`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Air.Blake3

/-! ## 1. 32-Bit Unsigned Word Primitives (`Nat` modulo `2^32`) -/

/-- Modulus `2^32 = 4294967296` for 32-bit unsigned BLAKE3 words. -/
def U32_MOD : Nat := 4294967296

theorem U32_MOD_eq : U32_MOD = 2 ^ 32 := rfl

/-- Exact 32-bit wrapping addition `(a + b) mod 2^32`. -/
def add32 (a b : Nat) : Nat := (a + b) % 2 ^ 32

/-- Exact 32-bit bitwise XOR (`Nat.xor` on `< 2^32` inputs). -/
def xor32 (a b : Nat) : Nat := Nat.xor (a % 2 ^ 32) (b % 2 ^ 32)

/-- Exact 32-bit rotate-right by `r` bits (`0 < r < 32`). -/
def rotr32 (r x : Nat) : Nat :=
  let w := x % 2 ^ 32
  w / 2 ^ r + (w % 2 ^ r) * 2 ^ (32 - r)

theorem add32_lt (a b : Nat) : add32 a b < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

theorem xor32_lt (a b : Nat) : xor32 a b < 2 ^ 32 :=
  Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem xor32_eq_xor {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    xor32 a b = Nat.xor a b := by
  simp [xor32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem rotr32_lt {r : Nat} (hr : r ≤ 32) (x : Nat) : rotr32 r x < 2 ^ 32 := by
  unfold rotr32
  dsimp only
  have hw : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x (by decide)
  have hpow : 2 ^ r * 2 ^ (32 - r) = 2 ^ 32 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hr]
  have hdiv : x % 2 ^ 32 / 2 ^ r < 2 ^ (32 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), Nat.mul_comm, hpow]
    exact hw
  have hmod : x % 2 ^ 32 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have h1 : (x % 2 ^ 32 % 2 ^ r) * 2 ^ (32 - r) + 2 ^ (32 - r) ≤ 2 ^ r * 2 ^ (32 - r) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hmod
  omega

/-! ## 2. Official BLAKE3 Constants, Schedule, & Domain Flags -/

/-- Official unmodified BLAKE3 initial vector `IV[0..7]`. -/
def BLAKE3_IV : Fin 8 → Nat
  | ⟨0, _⟩ => 0x6A09E667
  | ⟨1, _⟩ => 0xBB67AE85
  | ⟨2, _⟩ => 0x3C6EF372
  | ⟨3, _⟩ => 0xA54FF53A
  | ⟨4, _⟩ => 0x510E527F
  | ⟨5, _⟩ => 0x9B05688C
  | ⟨6, _⟩ => 0x1F83D9AB
  | ⟨7, _⟩ => 0x5BE0CD19

theorem BLAKE3_IV_lt (i : Fin 8) : BLAKE3_IV i < 2 ^ 32 :=
  (by decide : ∀ j : Fin 8, BLAKE3_IV j < 2 ^ 32) i

/-- Official BLAKE3 message permutation applied between rounds. -/
def MSG_PERM (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => ⟨2, by decide⟩
  | 1  => ⟨6, by decide⟩
  | 2  => ⟨3, by decide⟩
  | 3  => ⟨10, by decide⟩
  | 4  => ⟨7, by decide⟩
  | 5  => ⟨0, by decide⟩
  | 6  => ⟨4, by decide⟩
  | 7  => ⟨13, by decide⟩
  | 8  => ⟨1, by decide⟩
  | 9  => ⟨11, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨5, by decide⟩
  | 12 => ⟨9, by decide⟩
  | 13 => ⟨14, by decide⟩
  | 14 => ⟨15, by decide⟩
  | _  => ⟨8, by decide⟩

/-- The 8 quarter-round index quadruples `(ia, ib, ic, id)` per BLAKE3 round:
    `g ∈ 0..3` column step, `g ∈ 4..7` diagonal step. -/
def G_INDICES (g : Fin 8) (k : Fin 4) : Fin 16 :=
  match g.val, k.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨4, by decide⟩ | 0, 2 => ⟨8, by decide⟩  | 0, _ => ⟨12, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨5, by decide⟩ | 1, 2 => ⟨9, by decide⟩  | 1, _ => ⟨13, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨6, by decide⟩ | 2, 2 => ⟨10, by decide⟩ | 2, _ => ⟨14, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨7, by decide⟩ | 3, 2 => ⟨11, by decide⟩ | 3, _ => ⟨15, by decide⟩
  | 4, 0 => ⟨0, by decide⟩ | 4, 1 => ⟨5, by decide⟩ | 4, 2 => ⟨10, by decide⟩ | 4, _ => ⟨15, by decide⟩
  | 5, 0 => ⟨1, by decide⟩ | 5, 1 => ⟨6, by decide⟩ | 5, 2 => ⟨11, by decide⟩ | 5, _ => ⟨12, by decide⟩
  | 6, 0 => ⟨2, by decide⟩ | 6, 1 => ⟨7, by decide⟩ | 6, 2 => ⟨8, by decide⟩  | 6, _ => ⟨13, by decide⟩
  | _, 0 => ⟨3, by decide⟩ | _, 1 => ⟨4, by decide⟩ | _, 2 => ⟨9, by decide⟩  | _, _ => ⟨14, by decide⟩

/-- Precomputed 7-round message index schedule `MSG_SCHED[r][g][side]` matching `blake3_m2_v2.rs`. -/
def MSG_SCHED (r : Fin 7) (g : Fin 8) (side : Fin 2) : Fin 16 :=
  match r.val, g.val, side.val with
  | 0, 0, 0 => ⟨0, by decide⟩  | 0, 0, _ => ⟨1, by decide⟩
  | 0, 1, 0 => ⟨2, by decide⟩  | 0, 1, _ => ⟨3, by decide⟩
  | 0, 2, 0 => ⟨4, by decide⟩  | 0, 2, _ => ⟨5, by decide⟩
  | 0, 3, 0 => ⟨6, by decide⟩  | 0, 3, _ => ⟨7, by decide⟩
  | 0, 4, 0 => ⟨8, by decide⟩  | 0, 4, _ => ⟨9, by decide⟩
  | 0, 5, 0 => ⟨10, by decide⟩ | 0, 5, _ => ⟨11, by decide⟩
  | 0, 6, 0 => ⟨12, by decide⟩ | 0, 6, _ => ⟨13, by decide⟩
  | 0, _, 0 => ⟨14, by decide⟩ | 0, _, _ => ⟨15, by decide⟩
  | 1, 0, 0 => ⟨2, by decide⟩  | 1, 0, _ => ⟨6, by decide⟩
  | 1, 1, 0 => ⟨3, by decide⟩  | 1, 1, _ => ⟨10, by decide⟩
  | 1, 2, 0 => ⟨7, by decide⟩  | 1, 2, _ => ⟨0, by decide⟩
  | 1, 3, 0 => ⟨4, by decide⟩  | 1, 3, _ => ⟨13, by decide⟩
  | 1, 4, 0 => ⟨1, by decide⟩  | 1, 4, _ => ⟨11, by decide⟩
  | 1, 5, 0 => ⟨12, by decide⟩ | 1, 5, _ => ⟨5, by decide⟩
  | 1, 6, 0 => ⟨9, by decide⟩  | 1, 6, _ => ⟨14, by decide⟩
  | 1, _, 0 => ⟨15, by decide⟩ | 1, _, _ => ⟨8, by decide⟩
  | 2, 0, 0 => ⟨3, by decide⟩  | 2, 0, _ => ⟨4, by decide⟩
  | 2, 1, 0 => ⟨10, by decide⟩ | 2, 1, _ => ⟨12, by decide⟩
  | 2, 2, 0 => ⟨13, by decide⟩ | 2, 2, _ => ⟨2, by decide⟩
  | 2, 3, 0 => ⟨7, by decide⟩  | 2, 3, _ => ⟨14, by decide⟩
  | 2, 4, 0 => ⟨6, by decide⟩  | 2, 4, _ => ⟨5, by decide⟩
  | 2, 5, 0 => ⟨9, by decide⟩  | 2, 5, _ => ⟨0, by decide⟩
  | 2, 6, 0 => ⟨11, by decide⟩ | 2, 6, _ => ⟨15, by decide⟩
  | 2, _, 0 => ⟨8, by decide⟩  | 2, _, _ => ⟨1, by decide⟩
  | 3, 0, 0 => ⟨10, by decide⟩ | 3, 0, _ => ⟨7, by decide⟩
  | 3, 1, 0 => ⟨12, by decide⟩ | 3, 1, _ => ⟨9, by decide⟩
  | 3, 2, 0 => ⟨14, by decide⟩ | 3, 2, _ => ⟨3, by decide⟩
  | 3, 3, 0 => ⟨13, by decide⟩ | 3, 3, _ => ⟨15, by decide⟩
  | 3, 4, 0 => ⟨4, by decide⟩  | 3, 4, _ => ⟨0, by decide⟩
  | 3, 5, 0 => ⟨11, by decide⟩ | 3, 5, _ => ⟨2, by decide⟩
  | 3, 6, 0 => ⟨5, by decide⟩  | 3, 6, _ => ⟨8, by decide⟩
  | 3, _, 0 => ⟨1, by decide⟩  | 3, _, _ => ⟨6, by decide⟩
  | 4, 0, 0 => ⟨12, by decide⟩ | 4, 0, _ => ⟨13, by decide⟩
  | 4, 1, 0 => ⟨9, by decide⟩  | 4, 1, _ => ⟨11, by decide⟩
  | 4, 2, 0 => ⟨15, by decide⟩ | 4, 2, _ => ⟨10, by decide⟩
  | 4, 3, 0 => ⟨14, by decide⟩ | 4, 3, _ => ⟨8, by decide⟩
  | 4, 4, 0 => ⟨7, by decide⟩  | 4, 4, _ => ⟨2, by decide⟩
  | 4, 5, 0 => ⟨5, by decide⟩  | 4, 5, _ => ⟨3, by decide⟩
  | 4, 6, 0 => ⟨0, by decide⟩  | 4, 6, _ => ⟨1, by decide⟩
  | 4, _, 0 => ⟨6, by decide⟩  | 4, _, _ => ⟨4, by decide⟩
  | 5, 0, 0 => ⟨9, by decide⟩  | 5, 0, _ => ⟨14, by decide⟩
  | 5, 1, 0 => ⟨11, by decide⟩ | 5, 1, _ => ⟨5, by decide⟩
  | 5, 2, 0 => ⟨8, by decide⟩  | 5, 2, _ => ⟨12, by decide⟩
  | 5, 3, 0 => ⟨15, by decide⟩ | 5, 3, _ => ⟨1, by decide⟩
  | 5, 4, 0 => ⟨13, by decide⟩ | 5, 4, _ => ⟨3, by decide⟩
  | 5, 5, 0 => ⟨0, by decide⟩  | 5, 5, _ => ⟨10, by decide⟩
  | 5, 6, 0 => ⟨2, by decide⟩  | 5, 6, _ => ⟨6, by decide⟩
  | 5, _, 0 => ⟨4, by decide⟩  | 5, _, _ => ⟨7, by decide⟩
  | _, 0, 0 => ⟨11, by decide⟩ | _, 0, _ => ⟨15, by decide⟩
  | _, 1, 0 => ⟨5, by decide⟩  | _, 1, _ => ⟨0, by decide⟩
  | _, 2, 0 => ⟨1, by decide⟩  | _, 2, _ => ⟨9, by decide⟩
  | _, 3, 0 => ⟨8, by decide⟩  | _, 3, _ => ⟨6, by decide⟩
  | _, 4, 0 => ⟨14, by decide⟩ | _, 4, _ => ⟨10, by decide⟩
  | _, 5, 0 => ⟨2, by decide⟩  | _, 5, _ => ⟨12, by decide⟩
  | _, 6, 0 => ⟨3, by decide⟩  | _, 6, _ => ⟨4, by decide⟩
  | _, _, 0 => ⟨7, by decide⟩  | _, _, _ => ⟨13, by decide⟩

/-- Iterated `MSG_PERM` for `r` rounds (`permIter r i`). -/
def permIter : Nat → Fin 16 → Fin 16
  | 0, i => i
  | r + 1, i => permIter r (MSG_PERM i)

/-- Pure-kernel proof that `MSG_SCHED` matches iterating `MSG_PERM` across all 7 rounds. -/
theorem msg_sched_eq_permIter :
    ∀ (r : Fin 7) (g : Fin 8) (side : Fin 2),
      MSG_SCHED r g side = permIter r.val ⟨2 * g.val + side.val, by omega⟩ := by
  decide

/-- Standard BLAKE3 domain flags (`SPEC.md` §2). -/
def FLAG_CHUNK_START : Nat := 1
def FLAG_CHUNK_END : Nat := 2
def FLAG_ROOT : Nat := 8
def FLAG_DERIVE_KEY_CONTEXT : Nat := 32
def FLAG_DERIVE_KEY_MATERIAL : Nat := 64

/-- Note commitment flag `0x2B` (`CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT`). -/
def FLAG_CM : Nat := 0x2B
/-- Nullifier flag `0x4B` (`CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_MATERIAL`). -/
def FLAG_NF : Nat := 0x4B
/-- Merkle internal node flag `0x0B` (`CHUNK_START | CHUNK_END | ROOT`). -/
def FLAG_NODE : Nat := 0x0B

/-- Domain flags by compression index `c ∈ 0..21`: `c=0` commitment, `c=1` nullifier, `c≥2` Merkle node. -/
def compFlags (c : Nat) : Nat :=
  match c with
  | 0 => FLAG_CM
  | 1 => FLAG_NF
  | _ => FLAG_NODE

/-! ## 3. Exact Unmodified BLAKE3 Quarter-Round & Compression -/

/-- Exact BLAKE3 quarter-round `G(a, b, c, d, mx, my) -> (a', b', c', d')`
    with standard rotations `(16, 12, 8, 7)`. -/
def blake3G (a b c d mx my : Nat) : Nat × Nat × Nat × Nat :=
  let a1 := add32 (add32 a b) mx
  let d1 := rotr32 16 (xor32 d a1)
  let c1 := add32 c d1
  let b1 := rotr32 12 (xor32 b c1)
  let a2 := add32 (add32 a1 b1) my
  let d2 := rotr32 8 (xor32 d1 a2)
  let c2 := add32 c1 d2
  let b2 := rotr32 7 (xor32 b1 c2)
  (a2, b2, c2, d2)

theorem blake3G_lt (a b c d mx my : Nat) :
    let res := blake3G a b c d mx my
    res.1 < 2 ^ 32 ∧ res.2.1 < 2 ^ 32 ∧ res.2.2.1 < 2 ^ 32 ∧ res.2.2.2 < 2 ^ 32 := by
  unfold blake3G
  exact ⟨add32_lt _ _, rotr32_lt (by decide) _, add32_lt _ _, rotr32_lt (by decide) _⟩

/-- Update 4 disjoint lanes `(ia, ib, ic, id)` of a 16-word state via `blake3G`. -/
def applyG (v : Fin 16 → Nat) (g : Fin 8) (mx my : Nat) : Fin 16 → Nat :=
  let ia := G_INDICES g ⟨0, by decide⟩
  let ib := G_INDICES g ⟨1, by decide⟩
  let ic := G_INDICES g ⟨2, by decide⟩
  let id := G_INDICES g ⟨3, by decide⟩
  let (a', b', c', d') := blake3G (v ia) (v ib) (v ic) (v id) mx my
  fun k =>
    if k = ia then a'
    else if k = ib then b'
    else if k = ic then c'
    else if k = id then d'
    else v k

/-- One full BLAKE3 round (4 column `G`s followed by 4 diagonal `G`s) using message words `m`. -/
def blake3Round (v : Fin 16 → Nat) (m : Fin 16 → Nat) : Fin 16 → Nat :=
  let v0 := applyG v  ⟨0, by decide⟩ (m ⟨0, by decide⟩)  (m ⟨1, by decide⟩)
  let v1 := applyG v0 ⟨1, by decide⟩ (m ⟨2, by decide⟩)  (m ⟨3, by decide⟩)
  let v2 := applyG v1 ⟨2, by decide⟩ (m ⟨4, by decide⟩)  (m ⟨5, by decide⟩)
  let v3 := applyG v2 ⟨3, by decide⟩ (m ⟨6, by decide⟩)  (m ⟨7, by decide⟩)
  let v4 := applyG v3 ⟨4, by decide⟩ (m ⟨8, by decide⟩)  (m ⟨9, by decide⟩)
  let v5 := applyG v4 ⟨5, by decide⟩ (m ⟨10, by decide⟩) (m ⟨11, by decide⟩)
  let v6 := applyG v5 ⟨6, by decide⟩ (m ⟨12, by decide⟩) (m ⟨13, by decide⟩)
  applyG v6 ⟨7, by decide⟩ (m ⟨14, by decide⟩) (m ⟨15, by decide⟩)

/-- Initial 16-word BLAKE3 state for `(cv, counter, blockLen, flags)`. -/
def blake3InitState (cv : Fin 8 → Nat) (counter blockLen flags : Nat) : Fin 16 → Nat :=
  fun i =>
    if h : i.val < 8 then cv ⟨i.val, h⟩
    else if h2 : i.val < 12 then BLAKE3_IV ⟨i.val - 8, by omega⟩
    else match i.val with
      | 12 => counter % 2 ^ 32
      | 13 => (counter / 2 ^ 32) % 2 ^ 32
      | 14 => blockLen % 2 ^ 32
      | _  => flags % 2 ^ 32

/-- Permute 16 message words via `MSG_PERM`. -/
def permuteMsg (m : Fin 16 → Nat) : Fin 16 → Nat :=
  fun i => m (MSG_PERM i)

/-- Apply `n` rounds of BLAKE3 starting from `(v, m)`, permuting `m` after each round. -/
def blake3Rounds : Nat → (Fin 16 → Nat) → (Fin 16 → Nat) → Fin 16 → Nat
  | 0, v, _ => v
  | n + 1, v, m => blake3Rounds n (blake3Round v m) (permuteMsg m)

/-- Unmodified official single-chunk BLAKE3 compression (`7` rounds + `v[i] XOR v[i+8]` feedforward). -/
def blake3Compress (cv : Fin 8 → Nat) (block : Fin 16 → Nat)
    (counter blockLen flags : Nat) : Fin 8 → Nat :=
  let v0 := blake3InitState cv counter blockLen flags
  let vFin := blake3Rounds 7 v0 block
  fun i => xor32 (vFin ⟨i.val, by omega⟩) (vFin ⟨i.val + 8, by omega⟩)

theorem blake3Compress_lt (cv : Fin 8 → Nat) (block : Fin 16 → Nat)
    (counter blockLen flags : Nat) (i : Fin 8) :
    blake3Compress cv block counter blockLen flags i < 2 ^ 32 :=
  xor32_lt _ _

/-! ## 4. Kernel-Verified Official BLAKE3 Test Vectors (Pure `decide`, Zero `native_decide`) -/

set_option maxRecDepth 8000 in
/-- **Official BLAKE3 Test Vector 1 (empty input, 0 bytes, `flags = 0x0B`):**
    `af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262` (little-endian `u32` words). -/
theorem blake3_test_vector_empty :
    let out := blake3Compress BLAKE3_IV (fun _ => 0) 0 0 0x0B
    (List.finRange 8).map out =
    [0xb94913af, 0xa6a1f9f5, 0xea4d40a0, 0x49c9dc36,
     0xc925cb9b, 0xb712c1ad, 0xca939acc, 0x62321fe4] := by decide

set_option maxRecDepth 8000 in
/-- **Official BLAKE3 Test Vector 2 (`input_len = 64`, bytes `[0, 1, ..., 63]`, `flags = 0x0B`):**
    `4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98` (little-endian `u32` words).
    Exercises all 16 non-zero message words and all 7 rounds of `MSG_PERM`. -/
theorem blake3_test_vector_64B :
    let blk : Fin 16 → Nat := fun i =>
      let b := 4 * i.val
      b + (b + 1) * 256 + (b + 2) * 65536 + (b + 3) * 16777216
    let out := blake3Compress BLAKE3_IV blk 0 64 0x0B
    (List.finRange 8).map out =
    [0x4171ed4e, 0xd45c4aea, 0x6b6088b7, 0xe2463fd2,
     0xac9caf12, 0x7ddcaceb, 0xc76d4c1f, 0x981b51f2] := by decide

/-! ## 5. Epoch-by-Epoch Equivalence (14 Half-Rounds Matching `whir-m2-blake3-v2`) -/

/-- One half-round (`isDiag = false`: column `g=0..3`; `isDiag = true`: diagonal `g=4..7`)
    using `MSG_SCHED r`. -/
def blake3HalfRound (r : Fin 7) (isDiag : Bool) (block : Fin 16 → Nat) (v : Fin 16 → Nat) :
    Fin 16 → Nat :=
  let base := if isDiag then 4 else 0
  let g0 : Fin 8 := ⟨base + 0, by cases isDiag <;> decide⟩
  let g1 : Fin 8 := ⟨base + 1, by cases isDiag <;> decide⟩
  let g2 : Fin 8 := ⟨base + 2, by cases isDiag <;> decide⟩
  let g3 : Fin 8 := ⟨base + 3, by cases isDiag <;> decide⟩
  let v1 := applyG v  g0 (block (MSG_SCHED r g0 ⟨0, by decide⟩)) (block (MSG_SCHED r g0 ⟨1, by decide⟩))
  let v2 := applyG v1 g1 (block (MSG_SCHED r g1 ⟨0, by decide⟩)) (block (MSG_SCHED r g1 ⟨1, by decide⟩))
  let v3 := applyG v2 g2 (block (MSG_SCHED r g2 ⟨0, by decide⟩)) (block (MSG_SCHED r g2 ⟨1, by decide⟩))
  applyG v3 g3 (block (MSG_SCHED r g3 ⟨0, by decide⟩)) (block (MSG_SCHED r g3 ⟨1, by decide⟩))

/-- State at epoch `ep ∈ 0..14` for single-chunk compression `(BLAKE3_IV, block, 0, 64, flags)`. -/
def blake3EpochState (block : Fin 16 → Nat) (flags : Nat) : Nat → Fin 16 → Nat
  | 0 => blake3InitState BLAKE3_IV 0 64 flags
  | ep + 1 =>
    let prev := blake3EpochState block flags ep
    let r : Fin 7 := ⟨(ep / 2) % 7, Nat.mod_lt _ (by decide)⟩
    let isDiag : Bool := (ep % 2 == 1)
    blake3HalfRound r isDiag block prev

private theorem blake3Round_eq_two_halves (r : Fin 7) (block : Fin 16 → Nat) (v : Fin 16 → Nat) :
    blake3Round v (fun i => block (permIter r.val i)) =
      blake3HalfRound r true block (blake3HalfRound r false block v) := by
  unfold blake3Round blake3HalfRound
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
  have h00 := msg_sched_eq_permIter r ⟨0, by decide⟩ ⟨0, by decide⟩
  have h01 := msg_sched_eq_permIter r ⟨0, by decide⟩ ⟨1, by decide⟩
  have h10 := msg_sched_eq_permIter r ⟨1, by decide⟩ ⟨0, by decide⟩
  have h11 := msg_sched_eq_permIter r ⟨1, by decide⟩ ⟨1, by decide⟩
  have h20 := msg_sched_eq_permIter r ⟨2, by decide⟩ ⟨0, by decide⟩
  have h21 := msg_sched_eq_permIter r ⟨2, by decide⟩ ⟨1, by decide⟩
  have h30 := msg_sched_eq_permIter r ⟨3, by decide⟩ ⟨0, by decide⟩
  have h31 := msg_sched_eq_permIter r ⟨3, by decide⟩ ⟨1, by decide⟩
  have h40 := msg_sched_eq_permIter r ⟨4, by decide⟩ ⟨0, by decide⟩
  have h41 := msg_sched_eq_permIter r ⟨4, by decide⟩ ⟨1, by decide⟩
  have h50 := msg_sched_eq_permIter r ⟨5, by decide⟩ ⟨0, by decide⟩
  have h51 := msg_sched_eq_permIter r ⟨5, by decide⟩ ⟨1, by decide⟩
  have h60 := msg_sched_eq_permIter r ⟨6, by decide⟩ ⟨0, by decide⟩
  have h61 := msg_sched_eq_permIter r ⟨6, by decide⟩ ⟨1, by decide⟩
  have h70 := msg_sched_eq_permIter r ⟨7, by decide⟩ ⟨0, by decide⟩
  have h71 := msg_sched_eq_permIter r ⟨7, by decide⟩ ⟨1, by decide⟩
  dsimp only at h00 h01 h10 h11 h20 h21 h30 h31 h40 h41 h50 h51 h60 h61 h70 h71
  rw [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51, h60, h61, h70, h71]

/-- Exact equivalence between `blake3Compress` and the 14-epoch half-round state `blake3EpochState`. -/
theorem blake3Compress_eq_epoch14 (block : Fin 16 → Nat) (flags : Nat) :
    blake3Compress BLAKE3_IV block 0 64 flags =
      fun i => xor32 (blake3EpochState block flags 14 ⟨i.val, by omega⟩)
                     (blake3EpochState block flags 14 ⟨i.val + 8, by omega⟩) := by
  have hstep2 : ∀ (r : Fin 7),
      blake3EpochState block flags (2 * (r.val + 1)) =
        blake3HalfRound r true block
          (blake3HalfRound r false block (blake3EpochState block flags (2 * r.val))) := by
    intro r
    have heq : 2 * (r.val + 1) = (2 * r.val + 1) + 1 := by omega
    rw [heq]
    simp only [blake3EpochState]
    have h1 : (⟨(2 * r.val + 1) / 2 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = r := by
      ext; dsimp only; omega
    have h2 : (⟨2 * r.val / 2 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = r := by
      ext; dsimp only; omega
    have hm1 : ((2 * r.val + 1) % 2 == 1) = true := by
      have : (2 * r.val + 1) % 2 = 1 := by omega
      simp [this]
    have hm0 : (2 * r.val % 2 == 1) = false := by
      have : 2 * r.val % 2 = 0 := by omega
      simp [this]
    rw [h1, h2, hm1, hm0]
  have hiter : ∀ k (hk : k ≤ 7) (v : Fin 16 → Nat) (m : Fin 16 → Nat),
      (∀ i, m i = block (permIter (7 - k) i)) →
      v = blake3EpochState block flags (2 * (7 - k)) →
      blake3Rounds k v m = blake3EpochState block flags 14 := by
    intro k
    induction k with
    | zero =>
      intro _ v m _ hv
      simpa [blake3Rounds] using hv
    | succ k ih =>
      intro hk v m hm hv
      unfold blake3Rounds
      let r : Fin 7 := ⟨7 - (k + 1), by omega⟩
      have hmEq : m = fun i => block (permIter r.val i) := funext hm
      have hround : blake3Round v m = blake3EpochState block flags (2 * (7 - k)) := by
        have hsucc : 7 - k = r.val + 1 := by dsimp [r]; omega
        rw [hsucc, hstep2 r, hmEq, blake3Round_eq_two_halves r block v, hv]
      have hperm : ∀ i, permuteMsg m i = block (permIter (7 - k) i) := by
        intro i
        unfold permuteMsg
        rw [hm (MSG_PERM i)]
        have hsucc : 7 - k = (7 - (k + 1)) + 1 := by omega
        rw [hsucc]; rfl
      exact ih (by omega) (blake3Round v m) (permuteMsg m) hperm hround
  unfold blake3Compress
  dsimp only
  have h14 := hiter 7 (Nat.le_refl 7) (blake3InitState BLAKE3_IV 0 64 flags) block
    (fun i => rfl) rfl
  rw [h14]

/-- Disjointness of the 4 `G_INDICES` lanes within a half-round: `applyG` writes the 4 lanes
    of `g` independently of the other 3 quarter-rounds in the same half-round. -/
theorem blake3HalfRound_lane (r : Fin 7) (isDiag : Bool) (block : Fin 16 → Nat)
    (v : Fin 16 → Nat) (j : Fin 4) :
    let g : Fin 8 := ⟨(if isDiag then 4 else 0) + j.val, by cases isDiag <;> simp <;> omega⟩
    let ia := G_INDICES g ⟨0, by decide⟩
    let ib := G_INDICES g ⟨1, by decide⟩
    let ic := G_INDICES g ⟨2, by decide⟩
    let id := G_INDICES g ⟨3, by decide⟩
    let res := blake3G (v ia) (v ib) (v ic) (v id)
      (block (MSG_SCHED r g ⟨0, by decide⟩)) (block (MSG_SCHED r g ⟨1, by decide⟩))
    let v' := blake3HalfRound r isDiag block v
    v' ia = res.1 ∧ v' ib = res.2.1 ∧ v' ic = res.2.2.1 ∧ v' id = res.2.2.2 := by
  cases isDiag <;> match j with
    | ⟨0, _⟩ => simp [blake3HalfRound, applyG, G_INDICES]
    | ⟨1, _⟩ => simp [blake3HalfRound, applyG, G_INDICES]
    | ⟨2, _⟩ => simp [blake3HalfRound, applyG, G_INDICES]
    | ⟨3, _⟩ => simp [blake3HalfRound, applyG, G_INDICES]

/-! ## 6. Normative `private-spend-blake3/M2` Statement (`SPEC.md` §2) -/

/-- Exact hardcoded depth-20 BLAKE3 Merkle root `ROOT_T0` (`tree.json`, 8 `u32le` words). -/
def ROOT_T0 : Fin 8 → Nat
  | ⟨0, _⟩ => 612632117
  | ⟨1, _⟩ => 2129909794
  | ⟨2, _⟩ => 1889084066
  | ⟨3, _⟩ => 2488352936
  | ⟨4, _⟩ => 1367479843
  | ⟨5, _⟩ => 2813683299
  | ⟨6, _⟩ => 2281325261
  | ⟨_, _⟩ => 2871656358

theorem ROOT_T0_lt (i : Fin 8) : ROOT_T0 i < 2 ^ 32 :=
  (by decide : ∀ j : Fin 8, ROOT_T0 j < 2 ^ 32) i

/-- Concatenate two 8-word (32-byte) vectors into a 16-word (64-byte) BLAKE3 message block. -/
def concat8 (a b : Fin 8 → Nat) : Fin 16 → Nat :=
  fun i => if h : i.val < 8 then a ⟨i.val, h⟩ else b ⟨i.val - 8, by omega⟩

/-- Conditional left/right swap: `false ↦ cur ‖ sib`, `true ↦ sib ‖ cur`. -/
def swap8 (dir : Bool) (cur sib : Fin 8 → Nat) : Fin 16 → Nat :=
  if dir then concat8 sib cur else concat8 cur sib

/-- Climb `k ≤ 20` levels of the depth-20 BLAKE3 Merkle tree from `leaf = cm`. -/
def merkleClimbM2 (leaf : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) :
    (k : Nat) → k ≤ 20 → Fin 8 → Nat
  | 0, _ => leaf
  | k + 1, hk =>
    let prev := merkleClimbM2 leaf dirs sibs k (by omega)
    let idx : Fin 20 := ⟨k, hk⟩
    blake3Compress BLAKE3_IV (swap8 (dirs idx) prev (sibs idx)) 0 64 FLAG_NODE

/-- Normative `private-spend-blake3/M2` relation (`SPEC.md` §2):
    1. All witness words (`sk`, `noteRand`, `sibs`) are valid 32-bit unsigned integers `< 2^32`.
    2. `cm = BLAKE3_compress(IV, sk ‖ noteRand, 0, 64, 0x2B)` (note commitment).
    3. `nf = BLAKE3_compress(IV, sk ‖ cm, 0, 64, 0x4B)` (nullifier).
    4. Climbing 20 BLAKE3 Merkle levels (`flags = 0x0B`) from `cm` with `(dirs, sibs)` yields `root`. -/
def M2Relation (root nf sk noteRand : Fin 8 → Nat)
    (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) : Prop :=
  (∀ i : Fin 8, sk i < 2 ^ 32) ∧
  (∀ i : Fin 8, noteRand i < 2 ^ 32) ∧
  (∀ (d : Fin 20) (i : Fin 8), sibs d i < 2 ^ 32) ∧
  let cm := blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM
  nf = blake3Compress BLAKE3_IV (concat8 sk cm) 0 64 FLAG_NF ∧
  merkleClimbM2 cm dirs sibs 20 (Nat.le_refl 20) = root

/-- Existential `private-spend-blake3/M2` statement validity predicate (`M2Valid root nf`). -/
def M2Valid (root nf : Fin 8 → Nat) : Prop :=
  ∃ (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat),
    M2Relation root nf sk noteRand dirs sibs

end Air.Blake3
