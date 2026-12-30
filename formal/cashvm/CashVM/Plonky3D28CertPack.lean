import CashVM.Plonky3D28CertArith

/-!
# Certified Plonky3 `d28-p2-1tx-cap5` Packing, Stack & HEAD Functions (Module B: 16 / 102)

Certifies all 16 stack-manipulation, serialization/packing, and HEAD-parsing functions in
`d28-p2-1tx-cap5/code/blob1.hex`:

- Stack shuffles & drops (7):
  `fn[96]` (`0x0a`), `fn[98]` (`0x0f`), `fn[71]` (`0x16`), `fn[52]` (`0x19`),
  `fn[85]` (`0x20`), `fn[65]` (`0x3a`), `fn[59]` (`0x3c`)
- Packing, unpacking & FMA helpers (7):
  `fn[69]` (`0x0b`), `fn[36]` (`0x2e`), `fn[29]` (`0x48`), `fn[14]` (`0x4f`),
  `fn[84]` (`0x13`), `fn[35]` (`0x22`), `fn[37]` (`0x24`)
- HEAD flat input parsing (2):
  `fn[31]` (`0x43`), `fn[43]` (`0x42`)

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Additional ScriptNum Constant Lemmas for Module B -/

theorem p3_enc_161 : ByteArray.mk #[0xa1, 0x00] = encodeScriptNum (Int.ofNat 161) :=
  (encodeScriptNum_of_pos_bytes 161 [0xa1] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_21 : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_22 : ByteArray.mk #[0x16] = encodeScriptNum (Int.ofNat 22) :=
  (encodeScriptNum_of_pos_bytes 22 [0x16] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_23 : ByteArray.mk #[0x17] = encodeScriptNum (Int.ofNat 23) :=
  (encodeScriptNum_of_pos_bytes 23 [0x17] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_34 : ByteArray.mk #[0x22] = encodeScriptNum (Int.ofNat 34) :=
  (encodeScriptNum_of_pos_bytes 34 [0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_187 : ByteArray.mk #[0xbb, 0x00] = encodeScriptNum (Int.ofNat 187) :=
  (encodeScriptNum_of_pos_bytes 187 [0xbb] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_291 : ByteArray.mk #[0x23, 0x01] = encodeScriptNum (Int.ofNat 291) :=
  (encodeScriptNum_of_pos_bytes 291 [0x23, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_408 : ByteArray.mk #[0x98, 0x01] = encodeScriptNum (Int.ofNat 408) :=
  (encodeScriptNum_of_pos_bytes 408 [0x98, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_1024 : ByteArray.mk #[0x00, 0x04] = encodeScriptNum (Int.ofNat 1024) :=
  (encodeScriptNum_of_pos_bytes 1024 [0x00, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_2256 : ByteArray.mk #[0xd0, 0x08] = encodeScriptNum (Int.ofNat 2256) :=
  (encodeScriptNum_of_pos_bytes 2256 [0xd0, 0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_9803 : ByteArray.mk #[0x4b, 0x26] = encodeScriptNum (Int.ofNat 9803) :=
  (encodeScriptNum_of_pos_bytes 9803 [0x4b, 0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- Shared helper: `toBool (encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0)) = true`. -/
theorem p3_not_zero_toBool :
    toBool (encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0)) = true := by
  have h1 : encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) = ByteArray.mk #[1] :=
    encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h1]; decide

/-- Shared helper: `toBool (encodeScriptNum (if (Int.ofNat (k + 1) == 0) = true then 1 else 0)) = false`. -/
theorem p3_not_succ_toBool (k : Nat) :
    toBool (encodeScriptNum (if (Int.ofNat (k + 1) == 0) = true then 1 else 0)) = false := by
  have h0 : (Int.ofNat (k + 1) == 0) = false := rfl
  rw [h0]; decide

private theorem p3_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => simp [decodeNatLE]
  | cons b bs ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := b.toNat_lt
    have hmul : 256 * decodeNatLE bs + 256 ≤ 256 * 256 ^ bs.length := by
      have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt ih); simpa [Nat.mul_succ] using this
    omega

private theorem p3_splitSign_length : ∀ l : List UInt8, (splitSign l).2.length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: b' :: bs => by
    simp only [splitSign, List.length_cons]
    exact congrArg Nat.succ (p3_splitSign_length (b' :: bs))

private theorem p3_decodeScriptNumBytes_natAbs_lt (l : List UInt8) :
    (decodeScriptNumBytes l).natAbs < 256 ^ l.length := by
  unfold decodeScriptNumBytes
  have h1 : decodeNatLE (splitSign l).2 < 256 ^ l.length := by
    rw [← p3_splitSign_length l]; exact p3_decodeNatLE_lt _
  cases h : (splitSign l).1
  · simp [h]; exact h1
  · simp [h]; exact h1

/-- Shared helper: `ByteArray` of `data.size = 0` equals `ByteArray.empty`. -/
theorem p3_ba_eq_empty_of_size_zero {b : ByteArray} (h : b.data.size = 0) : b = ByteArray.empty := by
  apply ba_ext; apply Array.ext
  · exact h
  · intro i hi; omega

/-- Shared helper: `FitsNum` for any `ByteArray` of length `≤ 100` decoded via `decodeScriptNum`. -/
theorem p3_fits_decode_le100 (bs : ByteArray) (hsz : bs.data.size ≤ 100) :
    FitsNum (decodeScriptNum bs) := by
  have hlt : (decodeScriptNum bs).natAbs < 256 ^ 100 := by
    have h1 := p3_decodeScriptNumBytes_natAbs_lt bs.data.toList
    have h2 : bs.data.toList.length ≤ 100 := by simpa using hsz
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  exact fitsNum_of_natAbs_lt _ 100 (by decide) hlt

/-! ## Section 1: Stack Shuffles & Multi-Drop Helpers (7 Functions) -/

/-- **Certified `fn[96]` (`id=0x0a`, `ROLL3_AT5`, 6 ops):** rolls depth-5..3 triple `(c, b, a)` to top. -/
theorem cert_p3_fn96 :
    FnSpec p3FnOps_96 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 6 ∧
      ∃ (x0 x1 x2 a b c : ByteArray) (r : List ByteArray),
        sin = x0 :: x1 :: x2 :: a :: b :: c :: r ∧
        sout = a :: b :: c :: x0 :: x1 :: x2 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, a, b, c, r, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := c) (r' := x0 :: x1 :: x2 :: a :: b :: r) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := b) (r' := c :: x0 :: x1 :: x2 :: a :: r) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := a) (r' := b :: c :: x0 :: x1 :: x2 :: r) rfl
  exact runsTo_refl _

/-- **Certified `fn[98]` (`id=0x0f`, `ROLL3_AT10`, 6 ops):** rolls depth-10..8 triple to top. -/
theorem cert_p3_fn98 :
    FnSpec p3FnOps_98 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 6 ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 a b c : ByteArray) (r : List ByteArray),
        sin = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: a :: b :: c :: r ∧
        sout = a :: b :: c :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, x3, x4, x5, x6, x7, a, b, c, r, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide))
    (item := c) (r' := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: a :: b :: r) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide))
    (item := b) (r' := c :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: a :: r) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide))
    (item := a) (r' := b :: c :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: r) rfl
  exact runsTo_refl _

/-- **Certified `fn[71]` (`id=0x16`, `DROP_AT_K_AND_TOP5`, 12 ops):** drops item at depth `k`, then drops top 5 items. -/
theorem cert_p3_fn71 :
    FnSpec p3FnOps_71 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 12 ∧
      ∃ (k : Nat) (item x0 x1 x2 x3 x4 : ByteArray) (s r : List ByteArray),
        k < 256 ^ 10 ∧
        removeAt k s = some (item, x0 :: x1 :: x2 :: x3 :: x4 :: r) ∧
        sin = encodeScriptNum (Int.ofNat k) :: s ∧
        sout = r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, item, x0, x1, x2, x3, x4, s, r, hk, hrem, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) = 12)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small k hk) (item := item) (r' := x0 :: x1 :: x2 :: x3 :: x4 :: sout) hrem
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := x4) (r' := x0 :: x1 :: x2 :: x3 :: sout) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := x3) (r' := x0 :: x1 :: x2 :: sout) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_nip hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[52]` (`id=0x19`, `PICK4_AT161`, 8 ops):** picks 4 consecutive items starting at depth `161`. -/
theorem cert_p3_fn52 :
    FnSpec p3FnOps_52 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 8 ∧
      ∃ (s : List ByteArray) (a b c d : ByteArray),
        s[161]? = some a ∧ s[160]? = some b ∧ s[159]? = some c ∧ s[158]? = some d ∧
        sin = s ∧
        sout = d :: c :: b :: a :: s) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, s, a, b, c, d, ha, hb, hc, hd, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) = 8)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_161]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 161 (by decide)) (item := a) ha
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_161]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 161 (by decide)) (item := b) hb
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_161]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 161 (by decide)) (item := c) hc
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_161]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 161 (by decide)) (item := d) hd
  exact runsTo_refl _

/-- **Certified `fn[85]` (`id=0x20`, `DROP3_UNDER6`, 9 ops):** drops depths 8, 7, 6 (3 items below top 6). -/
theorem cert_p3_fn85 :
    FnSpec p3FnOps_85 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 9 ∧
      ∃ (x0 x1 x2 x3 x4 x5 d0 d1 d2 : ByteArray) (r : List ByteArray),
        sin = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: d0 :: d1 :: d2 :: r ∧
        sout = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, x3, x4, x5, d0, d1, d2, r, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) = 9)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide))
    (item := d2) (r' := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: d0 :: d1 :: r) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide))
    (item := d1) (r' := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: d0 :: r) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := d0) (r' := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: r) rfl
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- Helper: `removeAt (p.length + k) (p ++ q)` removes from `q` at index `k`. -/
theorem p3_removeAt_append_right (p q : List ByteArray) (k : Nat) (item : ByteArray) (q' : List ByteArray)
    (h : removeAt k q = some (item, q')) :
    removeAt (p.length + k) (p ++ q) = some (item, p ++ q') := by
  induction p with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, Nat.succ_add]
    unfold removeAt
    rw [ih]

/-- **Certified `fn[65]` (`id=0x3a`, `DROP_K_AND_3_UNDER21`, 11 ops):** drops item at depth `k`, then drops 3 items under top 21. -/
theorem cert_p3_fn65 :
    FnSpec p3FnOps_65 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 11 ∧
      ∃ (k : Nat) (item d0 d1 d2 : ByteArray) (s p r : List ByteArray),
        k < 256 ^ 10 ∧ p.length = 21 ∧
        removeAt k s = some (item, p ++ d0 :: d1 :: d2 :: r) ∧
        sin = encodeScriptNum (Int.ofNat k) :: s ∧
        sout = p ++ r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, item, d0, d1, d2, s, p, r, hk, hp, hrem, rfl, rfl⟩
  have hr23 : removeAt 23 (p ++ d0 :: d1 :: d2 :: r) = some (d2, p ++ d0 :: d1 :: r) := by
    have := p3_removeAt_append_right p (d0 :: d1 :: d2 :: r) 2 d2 (d0 :: d1 :: r) rfl
    simpa [hp] using this
  have hr22 : removeAt 22 (p ++ d0 :: d1 :: r) = some (d1, p ++ d0 :: r) := by
    have := p3_removeAt_append_right p (d0 :: d1 :: r) 1 d1 (d0 :: r) rfl
    simpa [hp] using this
  have hr21 : removeAt 21 (p ++ d0 :: r) = some (d0, p ++ r) := by
    have := p3_removeAt_append_right p (d0 :: r) 0 d0 r rfl
    simpa [hp] using this
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 11)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small k hk) (item := item) (r' := p ++ d0 :: d1 :: d2 :: r) hrem
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_23]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 23 (by decide)) (item := d2) (r' := p ++ d0 :: d1 :: r) hr23
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_22]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) (item := d1) (r' := p ++ d0 :: r) hr22
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_21]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 21 (by decide)) (item := d0) (r' := p ++ r) hr21
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[59]` (`id=0x3c`, `DROP4_UNDER16`, 12 ops):** drops 4 items buried under top 16. -/
theorem cert_p3_fn59 :
    FnSpec p3FnOps_59 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 12 ∧
      ∃ (p r : List ByteArray) (d0 d1 d2 d3 : ByteArray),
        p.length = 16 ∧
        sin = p ++ d0 :: d1 :: d2 :: d3 :: r ∧
        sout = p ++ r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, p, r, d0, d1, d2, d3, hp, rfl, rfl⟩
  have hr19 : removeAt 19 (p ++ d0 :: d1 :: d2 :: d3 :: r) = some (d3, p ++ d0 :: d1 :: d2 :: r) := by
    have := p3_removeAt_append_right p (d0 :: d1 :: d2 :: d3 :: r) 3 d3 (d0 :: d1 :: d2 :: r) rfl
    simpa [hp] using this
  have hr18 : removeAt 18 (p ++ d0 :: d1 :: d2 :: r) = some (d2, p ++ d0 :: d1 :: r) := by
    have := p3_removeAt_append_right p (d0 :: d1 :: d2 :: r) 2 d2 (d0 :: d1 :: r) rfl
    simpa [hp] using this
  have hr17 : removeAt 17 (p ++ d0 :: d1 :: r) = some (d1, p ++ d0 :: r) := by
    have := p3_removeAt_append_right p (d0 :: d1 :: r) 1 d1 (d0 :: r) rfl
    simpa [hp] using this
  have hr16 : removeAt 16 (p ++ d0 :: r) = some (d0, p ++ r) := by
    have := p3_removeAt_append_right p (d0 :: r) 0 d0 r rfl
    simpa [hp] using this
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) = 12)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_19]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 19 (by decide)) (item := d3) (r' := p ++ d0 :: d1 :: d2 :: r) hr19
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_18]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 18 (by decide)) (item := d2) (r' := p ++ d0 :: d1 :: r) hr18
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 17 (by decide)) (item := d1) (r' := p ++ d0 :: r) hr17
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) (item := d0) (r' := p ++ r) hr16
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 2: Unpacking, Packing & FMA Helpers (7 Functions) -/

/-- Exact stack result of `fn[69]` (`0x0b`, `UNP_U64_LOOP`) on `n` 8-byte unsigned little-endian chunks. -/
def p3UnpackU64Push (bs : ByteArray) : Nat → List ByteArray → List ByteArray
  | 0, acc => acc
  | k + 1, acc =>
    let v := encodeScriptNum (decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0]))
    p3UnpackU64Push (bs.extract 8 bs.size) k (v :: acc)

private theorem p3_fn69_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) :
    ∀ (n : Nat) (bs : ByteArray) (acc : List ByteArray),
      1 ≤ n → bs.size = 8 * n → n < 256 ^ 9 →
      RunsTo (10 * n)
        { ops := p3FnOps_69, ip := 1, codeSep := cs,
          stack := bs :: acc, altStack := alt,
          controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_69, ip := 11, codeSep := cs,
          stack := ByteArray.empty :: p3UnpackU64Push bs n acc, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro bs acc _ hsz hn
    have h8le : 8 ≤ bs.data.size := by change 8 ≤ bs.size; omega
    have hszC : (bs.extract 0 8).data.size = 8 := by
      change (bs.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide), hsz]; omega
    have hszCat : (bs.extract 0 8 ++ ByteArray.mk #[0]).data.size = 9 := by
      rw [ba_data_append, Array.size_append, hszC]; decide
    have hszRem : (bs.extract 8 bs.size).data.size = 8 * m := by
      change (bs.extract 8 bs.size).size = 8 * m; rw [ba_size_extract _ _ _ (by omega), hsz]; omega
    have hfitV : FitsNum (decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0])) :=
      p3_fits_decode_le100 _ (by omega)
    let v := encodeScriptNum (decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0]))
    cases m with
    | zero =>
      have hremEmpty : bs.extract 8 bs.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hszRem
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) = 10 * 1)
      apply rt_smallInt 8 hact1 (by decide) rfl
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 8 (by decide)) h8le
      apply rt_swap hact1 (by decide) rfl
      apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_cat hcfg hact1 (by decide) rfl (by omega)
      apply rt_bin2num hcfg hact1 (by decide) rfl (by omega) hfitV
      apply rt_swap hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      rw [show (bs.extract 8 bs.size).data.size = 0 from hszRem, hremEmpty]
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small 0 (by decide))
      simpa only [p3UnpackU64Push] using runsTo_until_exit
        { ops := p3FnOps_69, ip := 10, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: ByteArray.empty :: v :: acc,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl p3_not_zero_toBool
    | succ m' =>
      have hfitRem : FitsNum (Int.ofNat (8 * (m' + 1))) := fitsNum_small _ (by
        have : 8 * 256 ^ 9 < 256 ^ 10 := by decide
        omega)
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 10 * (m' + 1)))))))))) = 10 * (m' + 1 + 1))
      apply rt_smallInt 8 hact1 (by decide) rfl
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 8 (by decide)) h8le
      apply rt_swap hact1 (by decide) rfl
      apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_cat hcfg hact1 (by decide) rfl (by omega)
      apply rt_bin2num hcfg hact1 (by decide) rfl (by omega) hfitV
      apply rt_swap hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      rw [show (bs.extract 8 bs.size).data.size = 8 * (m' + 1) from hszRem]
      apply rt_not hcfg hact1 (by decide) rfl hfitRem
      have hcont := runsTo_until_continue
        { ops := p3FnOps_69, ip := 10, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (8 * (m' + 1)) == 0) = true then 1 else 0) :: bs.extract 8 bs.size :: v :: acc,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl (by
          rw [show 8 * (m' + 1) = (8 * m' + 7) + 1 from by omega]
          exact p3_not_succ_toBool (8 * m' + 7))
      apply runsTo_trans hcont
      dsimp only
      simpa only [p3UnpackU64Push] using ih (bs.extract 8 bs.size) (v :: acc) (by omega) hszRem (by omega)

/-- **Certified `fn[69]` (`id=0x0b`, `UNP_U64_LOOP`, `2 + 10 * n` steps):** unpacks `n` 8-byte unsigned u64s. -/
theorem cert_p3_fn69 :
    FnSpec p3FnOps_69 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (bs : ByteArray) (r : List ByteArray),
        1 ≤ n ∧ n < 256 ^ 9 ∧ bs.size = 8 * n ∧ cost = 2 + 10 * n ∧
        sin = bs :: r ∧
        sout = p3UnpackU64Push bs n r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, n, bs, r, hn1, hnLt, hsz, rfl, rfl, rfl⟩
  apply rt_cast_cost (by omega : 1 + (10 * n + (1 + 0)) = 2 + 10 * n)
  have hbeg := runsTo_begin
    { ops := p3FnOps_69, ip := 0, codeSep := cs,
      stack := bs :: r, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp; decide) rfl
  apply runsTo_trans hbeg
  dsimp only
  apply runsTo_trans (p3_fn69_loop tx idx cfg hcfg fnOut altOut cs ctrl hact n bs r hn1 hsz hnLt)
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[36]` (`id=0x2e`, `PK_EF24`, 23 ops):** packs canonical `P3EF3` into `p3Encode24 a` (24 bytes). -/
theorem cert_p3_fn36 :
    FnSpec p3FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 23 ∧
      ∃ (a : P3EF3) (b0 b1 b2 : ByteArray) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        padScriptNum (encodeScriptNum a.c0) 9 = some b0 ∧ b0.size = 9 ∧
        padScriptNum (encodeScriptNum a.c1) 9 = some b1 ∧ b1.size = 9 ∧
        padScriptNum (encodeScriptNum a.c2) 9 = some b2 ∧ b2.size = 9 ∧
        sin = pushP3EF3 a r ∧
        sout = p3Encode24 a :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b0, b1, b2, r, hc0, hc1, hc2, hp0, hs0, hp1, hs1, hp2, hs2, rfl, rfl⟩
  have he0 : p3EncodeU64LE a.c0 = b0.extract 0 8 := by unfold p3EncodeU64LE; rw [hp0]; rfl
  have he1 : p3EncodeU64LE a.c1 = b1.extract 0 8 := by unfold p3EncodeU64LE; rw [hp1]; rfl
  have he2 : p3EncodeU64LE a.c2 = b2.extract 0 8 := by unfold p3EncodeU64LE; rw [hp2]; rfl
  have hs0' : (b0.extract 0 8).data.size = 8 := by change (b0.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide), hs0]; decide
  have hs1' : (b1.extract 0 8).data.size = 8 := by change (b1.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide), hs1]; decide
  have hs2' : (b2.extract 0 8).data.size = 8 := by change (b2.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide), hs2]; decide
  unfold pushP3EF3 p3Encode24
  rw [he0, he1, he2]
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) = 23)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 2 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) hc0 hp0
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by change 8 ≤ b0.size; omega)
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 2 (by decide))
    (item := encodeScriptNum a.c1) (r' := b0.extract 0 8 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) hc1 hp1
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by change 8 ≤ b1.size; omega)
  apply rt_drop hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append, hs0', hs1']; decide)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 1 (by decide))
    (item := encodeScriptNum a.c2) (r' := (b0.extract 0 8 ++ b1.extract 0 8) :: r) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) hc2 hp2
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by change 8 ≤ b2.size; omega)
  apply rt_drop hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append, ba_data_append, Array.size_append, hs0', hs1', hs2']; decide)
  exact runsTo_refl _

/-- 18 zero bytes produced by `OP_0 PUSH(18) OP_NUM2BIN`. -/
def p3Zero18 : ByteArray := ByteArray.mk (encodeNatFixed 18 0).toArray

theorem p3_pad_zero18 : padScriptNum (encodeScriptNum 0) 18 = some p3Zero18 :=
  padScriptNum_ofNat_lt_fixed 17 0 (by decide)

theorem p3_zero18_size : p3Zero18.size = 18 := by decide

/-- Exact single 24-byte EF3 block packed into a 26-byte-stride integer (`fn[29]`, `0x48`). -/
def p3Pack26Block (blk : ByteArray) : Int :=
  let b0 := blk.extract 0 8
  let rem16 := blk.extract 8 24
  let mid := b0 ++ (p3Zero18 ++ rem16)
  let lo34 := mid.extract 0 34
  let hi8 := mid.extract 34 42
  decodeScriptNum ((lo34 ++ (p3Zero18 ++ hi8)) ++ ByteArray.mk #[0])

/-- Exact stack result of `fn[29]` (`0x48`, `PACK26_EF3_LOOP`) on `n` 24-byte EF3 elements. -/
def p3Pack26Push : ByteArray → Nat → List ByteArray → List ByteArray
  | _, 0, acc => acc
  | bs, k + 1, acc =>
    let v := encodeScriptNum (p3Pack26Block (bs.extract 0 24))
    p3Pack26Push (bs.extract 24 bs.size) k (v :: acc)

private theorem p3Pack26Push_succ (bs : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Pack26Push bs (k + 1) acc =
      p3Pack26Push (bs.extract 24 bs.size) k (encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc) := by
  conv => lhs; unfold p3Pack26Push

private theorem p3_fn29_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (m : Nat) (bs : ByteArray) (acc : List ByteArray)
    (hsz : bs.size = 24 * (m + 1)) (hm : m < 256 ^ 9) :
    RunsTo 25
      { ops := p3FnOps_29, ip := 1, codeSep := cs,
        stack := bs :: acc, altStack := alt,
        controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_29, ip := 26, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) = true then 1 else 0) ::
          bs.extract 24 bs.size :: encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc,
        altStack := alt, controlStack := .loop 0 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  have h24le : 24 ≤ bs.data.size := by change 24 ≤ bs.size; omega
  let blk := bs.extract 0 24
  have hszBlk : blk.size = 24 := by rw [ba_size_extract _ _ _ (by decide), hsz]; omega
  have hszB0 : (blk.extract 0 8).data.size = 8 := by change (blk.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide), hszBlk]; decide
  have hszR16 : (blk.extract 8 24).data.size = 16 := by change (blk.extract 8 24).size = 16; rw [ba_size_extract _ _ _ (by decide), hszBlk]; decide
  have hszZ18 : p3Zero18.data.size = 18 := p3_zero18_size
  have hszC1 : (p3Zero18 ++ blk.extract 8 24).data.size = 34 := by rw [ba_data_append, Array.size_append, hszZ18, hszR16]
  let mid := blk.extract 0 8 ++ (p3Zero18 ++ blk.extract 8 24)
  have hszMid : mid.data.size = 42 := by rw [ba_data_append, Array.size_append, hszB0, hszC1]
  have hszLo34 : (mid.extract 0 34).data.size = 34 := by change (mid.extract 0 34).size = 34; rw [ba_size_extract _ _ _ (by decide)]; change min 34 mid.data.size - 0 = 34; omega
  have hszHi8 : (mid.extract 34 42).data.size = 8 := by change (mid.extract 34 42).size = 8; rw [ba_size_extract _ _ _ (by decide)]; change min 42 mid.data.size - 34 = 8; omega
  have hszC2 : (p3Zero18 ++ mid.extract 34 42).data.size = 26 := by rw [ba_data_append, Array.size_append, hszZ18, hszHi8]
  have hszC3 : (mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)).data.size = 60 := by rw [ba_data_append, Array.size_append, hszLo34, hszC2]
  have hszC4 : ((mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)) ++ ByteArray.mk #[0]).data.size = 61 := by
    rw [ba_data_append, Array.size_append, hszC3]; decide
  have hfitV : FitsNum (decodeScriptNum ((mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)) ++ ByteArray.mk #[0])) :=
    p3_fits_decode_le100 _ (by omega)
  have hszRem : (bs.extract 24 bs.size).data.size = 24 * m := by
    change (bs.extract 24 bs.size).size = 24 * m; rw [ba_size_extract _ _ _ (by omega), hsz]; omega
  have hfitRem : FitsNum (Int.ofNat (24 * m)) := fitsNum_small _ (by
    have : 24 * 256 ^ 9 < 256 ^ 10 := by decide
    omega)
  have hvEq : encodeScriptNum (decodeScriptNum ((mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)) ++ ByteArray.mk #[0])) =
      encodeScriptNum (p3Pack26Block blk) := rfl
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))) = 25)
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_24]
  apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) h24le
  apply rt_swap hact1 (by decide) rfl
  apply rt_smallInt 8 hact1 (by decide) rfl
  apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 8 (by decide)) (by change 8 ≤ blk.size; omega)
  rw [hszBlk]
  apply rt_push .op0 ByteArray.empty hcfg hact1 (by decide) rfl (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_18, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact1 (by decide) rfl (fitsNum_small 18 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_zero18
  apply rt_swap hact1 (by decide) rfl
  apply rt_cat hcfg hact1 (by decide) rfl (by change (p3Zero18 ++ blk.extract 8 24).data.size ≤ 10000; omega)
  apply rt_cat hcfg hact1 (by decide) rfl (by change mid.data.size ≤ 10000; omega)
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_34]
  apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 34 (by decide)) (by change 34 ≤ mid.data.size; omega)
  rw [show mid.size = 42 from hszMid]
  apply rt_push .op0 ByteArray.empty hcfg hact1 (by decide) rfl (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_18, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact1 (by decide) rfl (fitsNum_small 18 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_zero18
  apply rt_swap hact1 (by decide) rfl
  apply rt_cat hcfg hact1 (by decide) rfl (by change (p3Zero18 ++ mid.extract 34 42).data.size ≤ 10000; omega)
  apply rt_cat hcfg hact1 (by decide) rfl (by change (mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)).data.size ≤ 10000; omega)
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact1 (by decide) rfl (by change ((mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)) ++ ByteArray.mk #[0]).data.size ≤ 10000; omega)
  apply rt_bin2num hcfg hact1 (by decide) rfl (by change ((mid.extract 0 34 ++ (p3Zero18 ++ mid.extract 34 42)) ++ ByteArray.mk #[0]).data.size ≤ 10000; omega) hfitV
  rw [hvEq]
  apply rt_swap hact1 (by decide) rfl
  apply rt_size hact1 (by decide) rfl
  rw [show (bs.extract 24 bs.size).data.size = 24 * m from hszRem]
  apply rt_not hcfg hact1 (by decide) rfl hfitRem
  exact runsTo_refl _

private theorem p3_fn29_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) :
    ∀ (n : Nat) (bs : ByteArray) (acc : List ByteArray),
      1 ≤ n → bs.size = 24 * n → n < 256 ^ 9 →
      RunsTo (26 * n)
        { ops := p3FnOps_29, ip := 1, codeSep := cs,
          stack := bs :: acc, altStack := alt,
          controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_29, ip := 27, codeSep := cs,
          stack := ByteArray.empty :: p3Pack26Push bs n acc, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro bs acc _ hsz hn
    have hszRem : (bs.extract 24 bs.size).data.size = 24 * m := by
      change (bs.extract 24 bs.size).size = 24 * m; rw [ba_size_extract _ _ _ (by omega), hsz]; omega
    cases m with
    | zero =>
      have hstep := p3_fn29_step tx idx cfg hcfg fn alt cs ctrl hact 0 bs acc hsz (by omega)
      have hremEmpty : bs.extract 24 bs.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hszRem
      apply rt_cast_cost (by decide : 25 + 1 = 26 * 1)
      refine runsTo_trans hstep ?_
      rw [hremEmpty, Nat.mul_zero]
      rw [show p3Pack26Push bs 1 acc = encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc from rfl]
      have hexit : RunsTo 1
          { ops := p3FnOps_29, ip := 26, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
              ByteArray.empty :: encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc,
            altStack := alt, controlStack := .loop 0 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_29, ip := 27, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl p3_not_zero_toBool
      exact hexit
    | succ m' =>
      have hstep := p3_fn29_step tx idx cfg hcfg fn alt cs ctrl hact (m' + 1) bs acc hsz (by omega)
      have hcont : RunsTo 1
          { ops := p3FnOps_29, ip := 26, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * (m' + 1)) == 0) = true then 1 else 0) ::
              bs.extract 24 bs.size :: encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc,
            altStack := alt, controlStack := .loop 0 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_29, ip := 1, codeSep := cs,
            stack := bs.extract 24 bs.size :: encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc,
            altStack := alt, controlStack := .loop 0 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl (by
          rw [show 24 * (m' + 1) = (24 * m' + 23) + 1 from by omega]
          exact p3_not_succ_toBool (24 * m' + 23))
      have hrest := ih (bs.extract 24 bs.size) (encodeScriptNum (p3Pack26Block (bs.extract 0 24)) :: acc) (by omega) hszRem (by omega)
      rw [p3Pack26Push_succ bs (m' + 1) acc]
      exact rt_cast_cost (by omega : 25 + (1 + 26 * (m' + 1)) = 26 * (m' + 1 + 1)) (runsTo_trans hstep (runsTo_trans hcont hrest))

/-- **Certified `fn[29]` (`id=0x48`, `PACK26_EF3_LOOP`, `2 + 26 * n` steps):** packs `n` 24-byte EF3s into 26-byte-stride integers. -/
theorem cert_p3_fn29 :
    FnSpec p3FnOps_29 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (bs : ByteArray) (r : List ByteArray),
        1 ≤ n ∧ n < 256 ^ 9 ∧ bs.size = 24 * n ∧ cost = 2 + 26 * n ∧
        sin = bs :: r ∧
        sout = p3Pack26Push bs n r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, n, bs, r, hn1, hnLt, hsz, rfl, rfl, rfl⟩
  apply rt_cast_cost (by omega : 1 + (26 * n + (1 + 0)) = 2 + 26 * n)
  have hbeg := runsTo_begin
    { ops := p3FnOps_29, ip := 0, codeSep := cs,
      stack := bs :: r, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp; decide) rfl
  apply runsTo_trans hbeg
  dsimp only
  apply runsTo_trans (p3_fn29_loop tx idx cfg hcfg fnOut altOut cs ctrl hact n bs r hn1 hsz hnLt)
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- Exact stack result of the 17-byte 3-lane unpack loop (`fn[14]`, `0x4f`). -/
def p3Unpack17x3Push : ByteArray → ByteArray → ByteArray → Nat → List ByteArray → List ByteArray
  | _, _, _, 0, acc => acc
  | b0, b1, b2, k + 1, acc =>
    let v0 := encodeScriptNum (decodeScriptNum (b0.extract 0 17) % P)
    let v1 := encodeScriptNum (decodeScriptNum (b1.extract 0 17) % P)
    let v2 := encodeScriptNum (decodeScriptNum (b2.extract 0 17) % P)
    p3Unpack17x3Push (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size) k (v2 :: v1 :: v0 :: acc)

private theorem p3Unpack17x3Push_succ (b0 b1 b2 : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Unpack17x3Push b0 b1 b2 (k + 1) acc =
      p3Unpack17x3Push (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size) k
        (encodeScriptNum (decodeScriptNum (b2.extract 0 17) % P) ::
         encodeScriptNum (decodeScriptNum (b1.extract 0 17) % P) ::
         encodeScriptNum (decodeScriptNum (b0.extract 0 17) % P) :: acc) := by
  conv => lhs; unfold p3Unpack17x3Push

/-- Nonnegativity predicate for all `n` 17-byte chunks of `(b0, b1, b2)`. -/
def p3Unpack17x3Nonneg : Nat → ByteArray → ByteArray → ByteArray → Prop
  | 0, _, _, _ => True
  | k + 1, b0, b1, b2 =>
    0 ≤ decodeScriptNum (b0.extract 0 17) ∧
    0 ≤ decodeScriptNum (b1.extract 0 17) ∧
    0 ≤ decodeScriptNum (b2.extract 0 17) ∧
    p3Unpack17x3Nonneg k (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size)

private theorem p3_fn14_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (m : Nat) (b0 b1 b2 : ByteArray) (acc : List ByteArray)
    (hm : m < 256 ^ 9)
    (hs0 : b0.size = 17 * (m + 1)) (hs1 : b1.size = 17 * (m + 1)) (hs2 : b2.size = 17 * (m + 1))
    (hnn0 : 0 ≤ decodeScriptNum (b0.extract 0 17))
    (hnn1 : 0 ≤ decodeScriptNum (b1.extract 0 17))
    (hnn2 : 0 ≤ decodeScriptNum (b2.extract 0 17)) :
    RunsTo 28
      { ops := p3FnOps_14, ip := 10, codeSep := cs,
        stack := b2 :: b1 :: b0 :: acc, altStack := alt,
        controlStack := .loop 9 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_14, ip := 38, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat (17 * m) == 0) = true then 1 else 0) ::
          b2.extract 17 b2.size :: b1.extract 17 b1.size :: b0.extract 17 b0.size ::
          encodeScriptNum (decodeScriptNum (b2.extract 0 17) % P) ::
          encodeScriptNum (decodeScriptNum (b1.extract 0 17) % P) ::
          encodeScriptNum (decodeScriptNum (b0.extract 0 17) % P) :: acc,
        altStack := alt, controlStack := .loop 9 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 9 false :: ctrl) = true := by simp [executionIsActive, hact]
  have h17_0 : 17 ≤ b0.data.size := by change 17 ≤ b0.size; omega
  have h17_1 : 17 ≤ b1.data.size := by change 17 ≤ b1.size; omega
  have h17_2 : 17 ≤ b2.data.size := by change 17 ≤ b2.size; omega
  have hc0 : (b0.extract 0 17).data.size = 17 := by change (b0.extract 0 17).size = 17; rw [ba_size_extract _ _ _ (by decide), hs0]; omega
  have hc1 : (b1.extract 0 17).data.size = 17 := by change (b1.extract 0 17).size = 17; rw [ba_size_extract _ _ _ (by decide), hs1]; omega
  have hc2 : (b2.extract 0 17).data.size = 17 := by change (b2.extract 0 17).size = 17; rw [ba_size_extract _ _ _ (by decide), hs2]; omega
  have hr2 : (b2.extract 17 b2.size).data.size = 17 * m := by change (b2.extract 17 b2.size).size = 17 * m; rw [ba_size_extract _ _ _ (by omega), hs2]; omega
  have hf0 : FitsNum (decodeScriptNum (b0.extract 0 17)) := p3_fits_decode_le100 _ (by omega)
  have hf1 : FitsNum (decodeScriptNum (b1.extract 0 17)) := p3_fits_decode_le100 _ (by omega)
  have hf2 : FitsNum (decodeScriptNum (b2.extract 0 17)) := p3_fits_decode_le100 _ (by omega)
  have hfitRem : FitsNum (Int.ofNat (17 * m)) := fitsNum_small _ (by
    have : 17 * 256 ^ 9 < 256 ^ 10 := by decide
    omega)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))) = 28)
  apply rt_rot hact1 (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 17 (by decide)) h17_0
  apply rt_toAlt hact1 (by decide) rfl
  apply rt_bin2num hcfg hact1 (by decide) rfl (by omega) hf0
  apply rt_push (.direct 9) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact1 (by decide) rfl hf0 hnn0
  apply rt_rot hact1 (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 17 (by decide)) h17_1
  apply rt_toAlt hact1 (by decide) rfl
  apply rt_bin2num hcfg hact1 (by decide) rfl (by omega) hf1
  apply rt_push (.direct 9) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact1 (by decide) rfl hf1 hnn1
  apply rt_rot hact1 (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 17 (by decide)) h17_2
  apply rt_toAlt hact1 (by decide) rfl
  apply rt_bin2num hcfg hact1 (by decide) rfl (by omega) hf2
  apply rt_push (.direct 9) _ hcfg hact1 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact1 (by decide) rfl hf2 hnn2
  apply rt_fromAlt hact1 (by decide) rfl
  apply rt_fromAlt hact1 (by decide) rfl
  apply rt_fromAlt hact1 (by decide) rfl
  apply rt_swap hact1 (by decide) rfl
  apply rt_rot hact1 (by decide) rfl
  apply rt_size hact1 (by decide) rfl
  rw [show (b2.extract 17 b2.size).data.size = 17 * m from hr2]
  apply rt_not hcfg hact1 (by decide) rfl hfitRem
  exact runsTo_refl _

private theorem p3_fn14_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) :
    ∀ (n : Nat) (b0 b1 b2 : ByteArray) (acc : List ByteArray),
      1 ≤ n → n < 256 ^ 9 →
      b0.size = 17 * n → b1.size = 17 * n → b2.size = 17 * n →
      p3Unpack17x3Nonneg n b0 b1 b2 →
      RunsTo (29 * n)
        { ops := p3FnOps_14, ip := 10, codeSep := cs,
          stack := b2 :: b1 :: b0 :: acc, altStack := alt,
          controlStack := .loop 9 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_14, ip := 39, codeSep := cs,
          stack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: p3Unpack17x3Push b0 b1 b2 n acc,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h1; omega
  | succ m ih =>
    intro b0 b1 b2 acc _ hn hs0 hs1 hs2 hnn
    rcases hnn with ⟨hnn0, hnn1, hnn2, hnnRest⟩
    have hr0 : (b0.extract 17 b0.size).data.size = 17 * m := by change (b0.extract 17 b0.size).size = 17 * m; rw [ba_size_extract _ _ _ (by omega), hs0]; omega
    have hr1 : (b1.extract 17 b1.size).data.size = 17 * m := by change (b1.extract 17 b1.size).size = 17 * m; rw [ba_size_extract _ _ _ (by omega), hs1]; omega
    have hr2 : (b2.extract 17 b2.size).data.size = 17 * m := by change (b2.extract 17 b2.size).size = 17 * m; rw [ba_size_extract _ _ _ (by omega), hs2]; omega
    let v0 := encodeScriptNum (decodeScriptNum (b0.extract 0 17) % P)
    let v1 := encodeScriptNum (decodeScriptNum (b1.extract 0 17) % P)
    let v2 := encodeScriptNum (decodeScriptNum (b2.extract 0 17) % P)
    cases m with
    | zero =>
      have hstep := p3_fn14_step tx idx cfg hcfg fn alt cs ctrl hact 0 b0 b1 b2 acc (by omega) hs0 hs1 hs2 hnn0 hnn1 hnn2
      have he0 : b0.extract 17 b0.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hr0
      have he1 : b1.extract 17 b1.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hr1
      have he2 : b2.extract 17 b2.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hr2
      apply rt_cast_cost (by decide : 28 + 1 = 29 * 1)
      refine runsTo_trans hstep ?_
      rw [he0, he1, he2, Nat.mul_zero]
      rw [show p3Unpack17x3Push b0 b1 b2 1 acc = v2 :: v1 :: v0 :: acc from rfl]
      have hexit : RunsTo 1
          { ops := p3FnOps_14, ip := 38, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
              ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: v2 :: v1 :: v0 :: acc,
            altStack := alt, controlStack := .loop 9 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_14, ip := 39, codeSep := cs,
            stack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: v2 :: v1 :: v0 :: acc,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 9 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl p3_not_zero_toBool
      exact hexit
    | succ m' =>
      have hstep := p3_fn14_step tx idx cfg hcfg fn alt cs ctrl hact (m' + 1) b0 b1 b2 acc (by omega) hs0 hs1 hs2 hnn0 hnn1 hnn2
      have hcont : RunsTo 1
          { ops := p3FnOps_14, ip := 38, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (17 * (m' + 1)) == 0) = true then 1 else 0) ::
              b2.extract 17 b2.size :: b1.extract 17 b1.size :: b0.extract 17 b0.size :: v2 :: v1 :: v0 :: acc,
            altStack := alt, controlStack := .loop 9 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_14, ip := 10, codeSep := cs,
            stack := b2.extract 17 b2.size :: b1.extract 17 b1.size :: b0.extract 17 b0.size :: v2 :: v1 :: v0 :: acc,
            altStack := alt, controlStack := .loop 9 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 9 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl (by
          rw [show 17 * (m' + 1) = (17 * m' + 16) + 1 from by omega]
          exact p3_not_succ_toBool (17 * m' + 16))
      have hrest := ih (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size)
        (v2 :: v1 :: v0 :: acc) (by omega) (by omega) hr0 hr1 hr2 hnnRest
      rw [p3Unpack17x3Push_succ b0 b1 b2 (m' + 1) acc]
      exact rt_cast_cost (by omega : 28 + (1 + 29 * (m' + 1)) = 29 * (m' + 1 + 1)) (runsTo_trans hstep (runsTo_trans hcont hrest))

/-- **Certified `fn[14]` (`id=0x4f`, `UNPACK17_3X11_LOOP`, 331 steps):** unpacks 3 × 187-byte packed
    accumulators into 11 `P3EF3` elements (17B per slot, reduced mod `P`). -/
theorem cert_p3_fn14 :
    FnSpec p3FnOps_14 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 331 ∧
      ∃ (z0 z1 z2 : Int) (b0 b1 b2 : ByteArray) (r : List ByteArray),
        FitsNum z0 ∧ FitsNum z1 ∧ FitsNum z2 ∧
        padScriptNum (encodeScriptNum z0) 187 = some b0 ∧ b0.size = 187 ∧
        padScriptNum (encodeScriptNum z1) 187 = some b1 ∧ b1.size = 187 ∧
        padScriptNum (encodeScriptNum z2) 187 = some b2 ∧ b2.size = 187 ∧
        p3Unpack17x3Nonneg 11 b0 b1 b2 ∧
        sin = encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: r ∧
        sout = p3Unpack17x3Push b0 b1 b2 11 r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, z0, z1, z2, b0, b1, b2, r, hz0, hz1, hz2, hp0, hs0, hp1, hs1, hp2, hs2, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (29 * 11 + (1 + (1 + 0)))))))))))) = 331)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_187]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 187 (by decide)) (by decide) hz2 hp2
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_187]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 187 (by decide)) (by decide) hz0 hp0
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_187]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 187 (by decide)) (by decide) hz1 hp1
  apply rt_rot hact (by decide) rfl
  have hbeg := runsTo_begin
    { ops := p3FnOps_14, ip := 9, codeSep := cs,
      stack := b2 :: b1 :: b0 :: r, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp; decide) rfl
  apply runsTo_trans hbeg
  dsimp only
  apply runsTo_trans (p3_fn14_loop tx idx cfg hcfg fnOut altOut cs ctrl hact 11 b0 b1 b2 r (by decide) (by decide) hs0 hs1 hs2 hnn)
  apply rt_2drop hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[84]` (`id=0x13`, `SLICE408_UNPACK`, 519 steps):** slices `408 B` (`51 × 8B`) at offset `off` and unpacks via `fn[69]`. -/
theorem cert_p3_fn84 :
    FnSpec p3FnOps_84 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 519 ∧
      ∃ (off : Nat) (bs : ByteArray) (r : List ByteArray),
        off < 256 ^ 10 ∧ off + 408 ≤ bs.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: bs :: r ∧
        sout = p3UnpackU64Push ((bs.extract off bs.size).extract 0 408) 51 r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, off, bs, r, hoff, hle, rfl, rfl⟩
  have h11 : encodeScriptNum (Int.ofNat 11) = p3FnId_69 :=
    encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hszRem : 408 ≤ (bs.extract off bs.size).data.size := by
    change 408 ≤ (bs.extract off bs.size).size
    rw [ba_size_extract _ _ _ (by omega)]; omega
  have hsz408 : ((bs.extract off bs.size).extract 0 408).size = 8 * 51 := by
    rw [ba_size_extract _ _ _ (by decide)]
    change min 408 (bs.extract off bs.size).data.size - 0 = 408; omega
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 10 * 51) + 0)))))) = 519)
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small off hoff) (by change off ≤ bs.size; omega)
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_408]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 408 (by decide)) hszRem
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  rw [h11]
  apply rt_invoke cert_p3_fn69 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
    ⟨hcfg, rfl, rfl, 51, (bs.extract off bs.size).extract 0 408, r, by decide, by decide, hsz408, rfl, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `fn[35]` (`id=0x22`, `MOD_MUL_INV16`, 11 steps):** rolls depth-2 raw bytes `bs`, decodes `% P`, multiplies by `p3Inv16` mod `P`. -/
theorem cert_p3_fn35 :
    FnSpec p3FnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 11 ∧
      ∃ (s0 s1 bs : ByteArray) (r : List ByteArray),
        bs.data.size ≤ 10000 ∧ FitsNum (decodeScriptNum bs) ∧ 0 ≤ decodeScriptNum bs ∧
        sin = s0 :: s1 :: bs :: r ∧
        sout = encodeScriptNum (fpMul (decodeScriptNum bs % P) p3Inv16) :: s0 :: s1 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, s0, s1, bs, r, hsz, hfit, hnn, rfl, rfl⟩
  have hcm : FpCanon (decodeScriptNum bs % P) :=
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hci : FpCanon p3Inv16 := by unfold FpCanon p3Inv16 P pGoldilocks; omega
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + 0))))))) = 11)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := bs) (r' := s0 :: s1 :: r) rfl
  apply rt_bin2num hcfg hact (by decide) rfl hsz hfit
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hfit hnn
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_inv16]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, decodeScriptNum bs % P, p3Inv16, s0 :: s1 :: r,
      fitsNum_canon hcm, fitsNum_canon hci, p3_canon_mul_fits hcm hci,
      Int.mul_nonneg hcm.1 hci.1, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `fn[37]` (`id=0x24`, `FMA3_BIN2NUM`, 47 steps):** rolls & `BIN2NUM`s 3 limbs `(b0, b1, b2)` from depth 6,
    evaluates 3-coordinate Horner step `((c_i * m + v_i) % P)` via 3× `fn[45]` (`0x1b`), and rolls `m` back on top. -/
theorem cert_p3_fn37 :
    FnSpec p3FnOps_37 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 47 ∧
      ∃ (m c0 c1 c2 : Int) (b0 b1 b2 : ByteArray) (r : List ByteArray),
        let v0 := decodeScriptNum b0
        let v1 := decodeScriptNum b1
        let v2 := decodeScriptNum b2
        b0.data.size ≤ 10000 ∧ b1.data.size ≤ 10000 ∧ b2.data.size ≤ 10000 ∧
        FitsNum m ∧ FitsNum c0 ∧ FitsNum c1 ∧ FitsNum c2 ∧
        FitsNum v0 ∧ FitsNum v1 ∧ FitsNum v2 ∧
        FitsNum (c0 * m) ∧ FitsNum (c0 * m + v0) ∧ 0 ≤ c0 * m + v0 ∧
        FitsNum (c1 * m) ∧ FitsNum (c1 * m + v1) ∧ 0 ≤ c1 * m + v1 ∧
        FitsNum (c2 * m) ∧ FitsNum (c2 * m + v2) ∧ 0 ≤ c2 * m + v2 ∧
        sin = encodeScriptNum m :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: b2 :: b1 :: b0 :: r ∧
        sout = encodeScriptNum m :: encodeScriptNum ((c2 * m + v2) % P) :: encodeScriptNum ((c1 * m + v1) % P) :: encodeScriptNum ((c0 * m + v0) % P) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, m, c0, c1, c2, b0, b1, b2, r,
    hb0, hb1, hb2, hm, hc0, hc1, hc2, hv0, hv1, hv2, hcm0, hs0, hn0, hcm1, hs1, hn1, hcm2, hs2, hn2, rfl, rfl⟩
  let v0 := decodeScriptNum b0
  let v1 := decodeScriptNum b1
  let v2 := decodeScriptNum b2
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 9 + (1 + (1 + (1 + 9 + (1 + (1 + (1 + 9 + (1 + (1 + 0))))))))))))))))))) = 47)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := b0) (r' := encodeScriptNum m :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: b2 :: b1 :: r) rfl
  apply rt_bin2num hcfg hact (by decide) rfl hb0 hv0
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := b1) (r' := encodeScriptNum v0 :: encodeScriptNum m :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: b2 :: r) rfl
  apply rt_bin2num hcfg hact (by decide) rfl hb1 hv1
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := b2) (r' := encodeScriptNum v1 :: encodeScriptNum v0 :: encodeScriptNum m :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: r) rfl
  apply rt_bin2num hcfg hact (by decide) rfl hb2 hv2
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_45 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn45 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_45) decode_p3FnBody_45
    ⟨hcfg, rfl, rfl, rfl, 6, c0, m, v0, encodeScriptNum v2, encodeScriptNum v1,
      encodeScriptNum c2 :: encodeScriptNum c1 :: r,
      encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: encodeScriptNum m :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: r,
      by decide, rfl, hc0, hm, hcm0, hv0, hs0, hn0, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_45 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn45 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_45) decode_p3FnBody_45
    ⟨hcfg, rfl, rfl, rfl, 5, c1, m, v1, encodeScriptNum ((c0 * m + v0) % P), encodeScriptNum v2,
      encodeScriptNum c2 :: r,
      encodeScriptNum ((c0 * m + v0) % P) :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum m :: encodeScriptNum c2 :: encodeScriptNum c1 :: r,
      by decide, rfl, hc1, hm, hcm1, hv1, hs1, hn1, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_45 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn45 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_45) decode_p3FnBody_45
    ⟨hcfg, rfl, rfl, rfl, 4, c2, m, v2, encodeScriptNum ((c1 * m + v1) % P), encodeScriptNum ((c0 * m + v0) % P),
      r,
      encodeScriptNum ((c1 * m + v1) % P) :: encodeScriptNum ((c0 * m + v0) % P) :: encodeScriptNum v2 :: encodeScriptNum m :: encodeScriptNum c2 :: r,
      by decide, rfl, hc2, hm, hcm2, hv2, hs2, hn2, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum m)
    (r' := encodeScriptNum ((c2 * m + v2) % P) :: encodeScriptNum ((c1 * m + v1) % P) :: encodeScriptNum ((c0 * m + v0) % P) :: r) rfl
  exact runsTo_refl _

/-! ## Section 3: HEAD Flat Input Parsing (2 Functions) -/

/-- Exact 10-field decomposition of the 9,803-byte flat HEAD proof payload (`fn[31]`, `0x43`). -/
def p3SplitHeadStack (h : ByteArray) (r : List ByteArray) : List ByteArray :=
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  let s9 := s8.extract 8 s8.size
  s9 :: s8.extract 0 8 :: s7.extract 0 8 :: s6.extract 0 32 :: s5.extract 0 32 ::
  s4.extract 0 291 :: s3.extract 0 1024 :: s2.extract 0 2256 :: s1.extract 0 3072 :: h.extract 0 3072 :: r

/-- **Certified `fn[31]` (`id=0x43`, `SPLIT_HEAD_FLAT`, 18 ops):** splits 9,803-byte HEAD blob into 10 fields. -/
theorem cert_p3_fn31 :
    FnSpec p3FnOps_31 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 18 ∧
      ∃ (h : ByteArray) (r : List ByteArray),
        h.size = 9803 ∧
        sin = h :: r ∧
        sout = p3SplitHeadStack h r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, h, r, hsz, rfl, rfl⟩
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  have hs1 : s1.size = 6731 := by rw [ba_size_extract _ _ _ (by omega), hsz]; decide
  have hs2 : s2.size = 3659 := by rw [ba_size_extract _ _ _ (by omega), hs1]; decide
  have hs3 : s3.size = 1403 := by rw [ba_size_extract _ _ _ (by omega), hs2]; decide
  have hs4 : s4.size = 379  := by rw [ba_size_extract _ _ _ (by omega), hs3]; decide
  have hs5 : s5.size = 88   := by rw [ba_size_extract _ _ _ (by omega), hs4]; decide
  have hs6 : s6.size = 56   := by rw [ba_size_extract _ _ _ (by omega), hs5]; decide
  have hs7 : s7.size = 24   := by rw [ba_size_extract _ _ _ (by omega), hs6]; decide
  have hs8 : s8.size = 16   := by rw [ba_size_extract _ _ _ (by omega), hs7]; decide
  unfold p3SplitHeadStack
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) = 18)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_3072]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3072 (by decide)) (by change 3072 ≤ h.size; omega)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_3072]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3072 (by decide)) (by change 3072 ≤ s1.size; omega)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_2256]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 2256 (by decide)) (by change 2256 ≤ s2.size; omega)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_1024]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1024 (by decide)) (by change 1024 ≤ s3.size; omega)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_291]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 291 (by decide)) (by change 291 ≤ s4.size; omega)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 32 (by decide)) (by change 32 ≤ s5.size; omega)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 32 (by decide)) (by change 32 ≤ s6.size; omega)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by change 8 ≤ s7.size; omega)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by change 8 ≤ s8.size; omega)
  exact runsTo_refl _

/-- Helper: `(a ++ b).extract 0 a.size = a`. -/
theorem p3_ba_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ _ _ (Nat.zero_le _), ba_data_append]
  apply Array.ext
  · rw [Array.size_extract, Array.size_append]; change min a.data.size (a.data.size + b.data.size) - 0 = a.data.size; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_left (by omega)]
    simp

/-- Helper: `(a ++ b).extract a.size (a ++ b).size = b`. -/
theorem p3_ba_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  have hs : (a ++ b).size = a.size + b.size := by
    change (a ++ b).data.size = a.data.size + b.data.size; rw [ba_data_append, Array.size_append]
  apply ba_ext; rw [ba_data_extract _ _ _ (by omega), ba_data_append]
  apply Array.ext
  · rw [Array.size_extract, Array.size_append, hs]
    change min (a.data.size + b.data.size) (a.data.size + b.data.size) - a.data.size = b.data.size; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_right (by change a.data.size ≤ a.data.size + i; omega)]
    congr 1; change a.data.size + i - a.data.size = i; omega

/-- 3-byte `OP_PUSHDATA2 0x264b` (9,803-byte) prefix authenticated by `fn[43]`. -/
def p3HeadPrefix : ByteArray := ByteArray.mk #[0x4d, 0x4b, 0x26]

/-- **Certified `fn[43]` (`id=0x42`, `READ_HEAD_FLAT`, 31 steps):** reads Input 0 unlocking bytecode,
    verifies exact `OP_PUSHDATA2 9803` framing (`4d4b26 ++ headPayload` with zero trailing bytes),
    and splits `headPayload` into all 10 HEAD fields via `fn[31]`. -/
theorem cert_p3_fn43 :
    FnSpec p3FnOps_43 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 31 ∧
      ∃ (inp0 : TxInput) (h : ByteArray) (r : List ByteArray),
        tx.inputs[0]? = some inp0 ∧
        inp0.unlockingBytecode = p3HeadPrefix ++ h ∧
        h.size = 9803 ∧
        sin = r ∧
        sout = p3SplitHeadStack h r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, inp0, h, r, hinp0, hcode, hsz, rfl, rfl⟩
  have hszFull : inp0.unlockingBytecode.data.size = 9806 := by
    rw [hcode, ba_data_append, Array.size_append]; change p3HeadPrefix.size + h.size = 9806
    rw [hsz]; decide
  have hexPref : inp0.unlockingBytecode.extract 0 3 = p3HeadPrefix := by
    rw [hcode]; exact p3_ba_extract_append_left p3HeadPrefix h
  have hexBody : inp0.unlockingBytecode.extract 3 inp0.unlockingBytecode.size = h := by
    rw [hcode]; exact p3_ba_extract_append_right p3HeadPrefix h
  have hexAll : h.extract 0 9803 = h := by
    apply ba_ext; rw [ba_data_extract _ _ _ (by decide)]
    apply Array.ext
    · rw [Array.size_extract]; change min 9803 h.size - 0 = h.size; omega
    · intro i hi1 hi2; simp [Array.getElem_extract]
  have hexRem : h.extract 9803 h.size = ByteArray.empty :=
    p3_ba_eq_empty_of_size_zero (by change (h.extract 9803 h.size).size = 0; rw [ba_size_extract _ _ _ (by omega), hsz]; decide)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 18 + 0)))))))))))) = 31)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 0 (by decide)) hinp0 (by omega)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (by change 3 ≤ inp0.unlockingBytecode.data.size; omega)
  rw [hexPref, hexBody]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 3) p3HeadPrefix hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_9803]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 9803 (by decide)) (by change 9803 ≤ h.size; omega)
  rw [hexAll, hexRem]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 1) p3FnId_31 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn31 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_31) decode_p3FnBody_31
    ⟨hcfg, rfl, rfl, rfl, h, sin, hsz, rfl, rfl⟩
  exact runsTo_refl _

end CashVM.Plonky3D28Cert
