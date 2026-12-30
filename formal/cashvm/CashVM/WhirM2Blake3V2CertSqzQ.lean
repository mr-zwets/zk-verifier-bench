import CashVM.HoareStep
import CashVM.WhirM2Blake3V2Spec
import CashVM.WhirM2Blake3V2CertSqz

/-!
# CashVM.WhirM2Blake3V2CertSqzQ

Direct zero-`sorry` Lean 4 separate-specification certification of `m2v2FnBody_68`
(`SQZ_Q_VERIFY`, 161 B, 152 ops, `id = 0x1c`, 3 loops, 1 if, 0 calls):
verifies strict ascending sorting of `qBlob` (`0 < m ≤ min count 30`), `< domSize` upper bound,
O(1) per-query Fiat-Shamir SHA-256 block match for all `j < count`, exact bitmask coverage
`sqzQBitmask posBlob = 2^m - 1`, and returns the final Fiat-Shamir block hash
`sqzQBlockHash st ((count + 7) / 8 - 1)` on the stack!

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert hiding merkleHeapClimb
open CashVM.WhirD13V2Spec
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: O(1) Opcode Accessors & Bitmask/LE Helpers -/

private theorem fn68_size : m2v2FnOps_68.size = 152 := by
  simp only [m2v2FnOps_68, m2v2Fn_68__t0_0, m2v2Fn_68__t0_1, Array.size_append,
             m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1, m2v2Fn_68__sz_c2, m2v2Fn_68__sz_c3]

private theorem fn68_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_68[i]'(by rw [fn68_size]; omega) = m2v2Fn_68__c0[i]'(by rw [m2v2Fn_68__sz_c0]; omega) := by
  simp only [m2v2FnOps_68, m2v2Fn_68__t0_0, m2v2Fn_68__t0_1]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2Fn_68__sz_c0]; omega)]

private theorem fn68_c1 (i : Nat) (hi1 : 40 ≤ i) (hi2 : i < 80) :
    m2v2FnOps_68[i]'(by rw [fn68_size]; omega) = m2v2Fn_68__c1[i - 40]'(by rw [m2v2Fn_68__sz_c1]; omega) := by
  simp only [m2v2FnOps_68, m2v2Fn_68__t0_0, m2v2Fn_68__t0_1]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_68__sz_c0]; omega)]
  simp only [m2v2Fn_68__sz_c0]

private theorem fn68_c2 (i : Nat) (hi1 : 80 ≤ i) (hi2 : i < 120) :
    m2v2FnOps_68[i]'(by rw [fn68_size]; omega) = m2v2Fn_68__c2[i - 80]'(by rw [m2v2Fn_68__sz_c2]; omega) := by
  simp only [m2v2FnOps_68, m2v2Fn_68__t0_0, m2v2Fn_68__t0_1]
  rw [Array.getElem_append_right (by simp only [Array.size_append, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]; omega)]
  simp only [Array.size_append, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]
  rw [Array.getElem_append_left (by rw [m2v2Fn_68__sz_c2]; omega)]

private theorem fn68_c3 (i : Nat) (hi1 : 120 ≤ i) (hi2 : i < 152) :
    m2v2FnOps_68[i]'(by rw [fn68_size]; omega) = m2v2Fn_68__c3[i - 120]'(by rw [m2v2Fn_68__sz_c3]; omega) := by
  simp only [m2v2FnOps_68, m2v2Fn_68__t0_0, m2v2Fn_68__t0_1]
  rw [Array.getElem_append_right (by simp only [Array.size_append, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]; omega)]
  simp only [Array.size_append, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]
  rw [Array.getElem_append_right (by rw [m2v2Fn_68__sz_c2]; omega)]
  simp only [m2v2Fn_68__sz_c2]
  congr 1

private theorem fn68_then_nonctrl :
    ∀ k (hk : k < 49), isNonControlOp (m2v2FnOps_68[70 + k]'(by rw [fn68_size]; omega)) = true := by
  have h1 : ∀ j : Fin 10, isNonControlOp (m2v2Fn_68__c1[30 + j.val]'(by have := j.isLt; rw [m2v2Fn_68__sz_c1]; omega)) = true := by decide
  have h2 : ∀ j : Fin 39, isNonControlOp (m2v2Fn_68__c2[j.val]'(by have := j.isLt; rw [m2v2Fn_68__sz_c2]; omega)) = true := by decide
  intro k hk
  by_cases hlt : k < 10
  · rw [fn68_c1 (70 + k) (by omega) (by omega)]
    have heq : 70 + k - 40 = 30 + k := by omega
    simp only [heq]; exact h1 ⟨k, hlt⟩
  · rw [fn68_c2 (70 + k) (by omega) (by omega)]
    have heq : 70 + k - 80 = k - 10 := by omega
    simp only [heq]; exact h2 ⟨k - 10, by omega⟩

private theorem fn68_else_nonctrl :
    ∀ k (hk : k < 4), isNonControlOp (m2v2FnOps_68[120 + k]'(by rw [fn68_size]; omega)) = true := by
  have h3 : ∀ j : Fin 4, isNonControlOp (m2v2Fn_68__c3[j.val]'(by have := j.isLt; rw [m2v2Fn_68__sz_c3]; omega)) = true := by decide
  intro k hk
  rw [fn68_c3 (120 + k) (by omega) (by omega)]
  have heq : 120 + k - 120 = k := by omega
  simp only [heq]; exact h3 ⟨k, hk⟩

private theorem encodeScriptNum_neg1_sq : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem encodeNotInt_nat_sq (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem ba_empty_of_size_zero_sq {bs : ByteArray} (h : bs.size = 0) : bs = ByteArray.empty := by
  apply ba_ext; apply Array.ext
  · change bs.size = 0; exact h
  · intro i hi; change i < bs.size at hi; omega

private theorem ba_size_append_sq (a b : ByteArray) : (a ++ b).data.size = a.size + b.size := by
  rw [ba_data_append, Array.size_append]; rfl

private def encodeNat4_sq (n : Nat) : ByteArray :=
  ByteArray.mk (encodeNatFixed 4 n).toArray

private theorem encodeNat4_sq_zero : encodeNat4_sq 0 = ByteArray.mk #[0x00, 0x00, 0x00, 0x00] := rfl
private theorem encodeNat4_sq_size (n : Nat) : (encodeNat4_sq n).size = 4 := rfl

private theorem encodeScriptNum_2_sq : encodeScriptNum (Int.ofNat 2) = ByteArray.mk #[0x02] :=
  encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem nat_lor_mod_256_sq (a b : Nat) : (a ||| b) % 256 = (a % 256) ||| (b % 256) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : ∀ x : Nat, (x % 256).testBit i = (decide (i < 8) && x.testBit i) := fun x => by
    simpa only [show (256 : Nat) = 2 ^ 8 by decide] using Nat.testBit_mod_two_pow x 8 i
  rw [h1, Nat.testBit_or, Nat.testBit_or, h1, h1]
  cases decide (i < 8) <;> simp

private theorem nat_lor_div_256_sq (a b : Nat) : (a ||| b) / 256 = (a / 256) ||| (b / 256) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : ∀ x : Nat, (x / 256).testBit i = x.testBit (8 + i) := fun x => by
    have hs : x / 256 = x >>> 8 := by rw [Nat.shiftRight_eq_div_pow]
    rw [hs, Nat.testBit_shiftRight]
  rw [h1, Nat.testBit_or, Nat.testBit_or, h1, h1]

private theorem uint8_ofNat_lor_sq (a b : Nat) :
    UInt8.ofNat (a % 256) ||| UInt8.ofNat (b % 256) = UInt8.ofNat ((a ||| b) % 256) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (a % 256 % 256) ||| (b % 256 % 256) = (a ||| b) % 256 % 256
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, nat_lor_mod_256_sq]

private theorem zipBytes_4_sq (f : UInt8 → UInt8 → UInt8) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    zipBytes f (ByteArray.mk #[a0, a1, a2, a3]) (ByteArray.mk #[b0, b1, b2, b3]) =
      some (ByteArray.mk #[f a0 b0, f a1 b1, f a2 b2, f a3 b3]) := by
  unfold zipBytes
  simp only [ByteArray.size, Array.size, List.length_cons, List.length_nil, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
             Nat.add_zero, Nat.sub_zero, Nat.div_one, List.range', List.forIn_cons, List.forIn_nil,
             ByteArray.emptyWithCapacity, ByteArray.push, ByteArray.get!, Array.getD, Array.push,
             bind, pure]
  rfl

private theorem zipBytes_or_encodeNat4_sq (a b : Nat) :
    zipBytes (· ||| ·) (encodeNat4_sq a) (encodeNat4_sq b) = some (encodeNat4_sq (a ||| b)) := by
  unfold encodeNat4_sq encodeNatFixed
  change zipBytes (· ||| ·)
    (ByteArray.mk #[UInt8.ofNat (a % 256), UInt8.ofNat (a / 256 % 256), UInt8.ofNat (a / 256 / 256 % 256), UInt8.ofNat (a / 256 / 256 / 256 % 256)])
    (ByteArray.mk #[UInt8.ofNat (b % 256), UInt8.ofNat (b / 256 % 256), UInt8.ofNat (b / 256 / 256 % 256), UInt8.ofNat (b / 256 / 256 / 256 % 256)]) =
    some (ByteArray.mk #[UInt8.ofNat ((a ||| b) % 256), UInt8.ofNat ((a ||| b) / 256 % 256), UInt8.ofNat ((a ||| b) / 256 / 256 % 256), UInt8.ofNat ((a ||| b) / 256 / 256 / 256 % 256)])
  rw [zipBytes_4_sq]
  congr 1; apply ba_ext; apply Array.ext_iff.mpr
  refine ⟨rfl, fun i h1 _ => ?_⟩
  have h1' : i < 4 := h1
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact uint8_ofNat_lor_sq a b
  · change UInt8.ofNat (a / 256 % 256) ||| UInt8.ofNat (b / 256 % 256) = UInt8.ofNat ((a ||| b) / 256 % 256)
    rw [uint8_ofNat_lor_sq, nat_lor_div_256_sq]
  · change UInt8.ofNat (a / 256 / 256 % 256) ||| UInt8.ofNat (b / 256 / 256 % 256) = UInt8.ofNat ((a ||| b) / 256 / 256 % 256)
    rw [uint8_ofNat_lor_sq, nat_lor_div_256_sq, nat_lor_div_256_sq]
  · change UInt8.ofNat (a / 256 / 256 / 256 % 256) ||| UInt8.ofNat (b / 256 / 256 / 256 % 256) = UInt8.ofNat ((a ||| b) / 256 / 256 / 256 % 256)
    rw [uint8_ofNat_lor_sq, nat_lor_div_256_sq, nat_lor_div_256_sq, nat_lor_div_256_sq]

private theorem decodeScriptNum_encodeNat4_sq_zero (n : Nat) (hn : n < 2 ^ 32) :
    decodeScriptNum (encodeNat4_sq n ++ ByteArray.mk #[0x00]) = Int.ofNat n := by
  have hz : ByteArray.mk #[0x00] = zeroByte := rfl
  rw [hz, decodeScriptNum_append_zero]
  change Int.ofNat (decodeNatLE (encodeNatFixed 4 n)) = Int.ofNat n
  congr 1
  have hu : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by
    change (BitVec.ofNat 8 x).toNat = x % 256; simp [BitVec.toNat_ofNat]
  simp only [encodeNatFixed, decodeNatLE, hu, Nat.mod_mod]
  omega

private theorem decodeNatLE_lt_pow_sq (bs : List UInt8) : decodeNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    omega

private theorem readU32LE_lt_sq (bs : ByteArray) (off : Nat) : readU32LE bs off < 2 ^ 32 := by
  unfold readU32LE
  have hlen : (bs.extract off (off + 4)).data.toList.length ≤ 4 := by
    change (bs.extract off (off + 4)).data.size ≤ 4
    rw [ba_data_extract bs off (off + 4) (by omega), Array.size_extract]; omega
  have hlt := decodeNatLE_lt_pow_sq (bs.extract off (off + 4)).data.toList
  have hpow : 256 ^ (bs.extract off (off + 4)).data.toList.length ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) hlen
  have h256 : 256 ^ 4 = 2 ^ 32 := by decide
  omega

private theorem readU32LE_fitsNum_sq (bs : ByteArray) (off : Nat) :
    FitsNum (Int.ofNat (readU32LE bs off)) := by
  have hlt := readU32LE_lt_sq bs off
  exact fitsNum_of_natAbs_lt _ 5 (by decide) (by change readU32LE bs off < 256 ^ 5; omega)

private theorem sqzQBitmask_append_sq (xs ys : List UInt8) :
    sqzQBitmask (xs ++ ys) = sqzQBitmask xs ||| sqzQBitmask ys := by
  induction xs with
  | nil => simp [sqzQBitmask]
  | cons p ps ih => simp only [List.cons_append, sqzQBitmask, ih, Nat.or_assoc]

private theorem ba_extract_toList_cons_sq (bs : ByteArray) (j n : Nat) (hjn : j < n) (hn : n ≤ bs.size) :
    (bs.extract j n).data.toList = bs.data.getD j 0 :: (bs.extract (j + 1) n).data.toList := by
  have hj : j < bs.data.size := by change j < bs.size; omega
  have hget : bs.data.getD j 0 = bs.data[j]'hj := by simp [Array.getD, show j < bs.size by omega]
  rw [hget, ba_data_extract bs j n (by omega), ba_data_extract bs (j + 1) n (by omega)]
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  have hlen : bs.data.toList.length = bs.data.size := rfl
  have h1 : j < bs.data.toList.length := by omega
  have hdrop : List.drop j bs.data.toList = bs.data.toList[j]'h1 :: List.drop (j + 1) bs.data.toList :=
    List.drop_eq_getElem_cons h1
  rw [hdrop, show n - j = (n - (j + 1)) + 1 by omega, List.take_succ_cons]
  rfl

private theorem ba_extract1_decode_sq (bs : ByteArray) (j : Nat) (hj : j < bs.size) :
    decodeScriptNum (bs.extract j (j + 1) ++ ByteArray.mk #[0x00]) = Int.ofNat (bs.data.getD j 0).toNat := by
  have hz : ByteArray.mk #[0x00] = zeroByte := rfl
  rw [hz, decodeScriptNum_append_zero]
  have hlist : (bs.extract j (j + 1)).data.toList = [bs.data.getD j 0] := by
    rw [ba_extract_toList_cons_sq bs j (j + 1) (by omega) (by omega)]
    have hemp : (bs.extract (j + 1) (j + 1)).data.toList = [] := by
      have hsz : (bs.extract (j + 1) (j + 1)).size = 0 := by rw [ba_size_extract bs (j + 1) (j + 1) (by omega)]; omega
      exact List.eq_nil_of_length_eq_zero hsz
    rw [hemp]
  rw [hlist]; simp [decodeNatLE]

private theorem ba_extract_toList_append_sq (bs : ByteArray) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (_hc : c ≤ bs.size) :
    (bs.extract a c).data.toList = (bs.extract a b).data.toList ++ (bs.extract b c).data.toList := by
  rw [ba_data_extract bs a c (by omega), ba_data_extract bs a b (by omega), ba_data_extract bs b c (by omega)]
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  have h1 : c - a = (b - a) + (c - b) := by omega
  rw [h1, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

/-! ## Section 1: Phase Lemmas for `m2v2FnBody_68` (`SQZ_Q_VERIFY`, 152 ops) -/

set_option maxRecDepth 2000 in
private theorem fn68_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m : Nat) (rest altOut : List ByteArray)
    (hposSz : posBlob.size = count) (hcountLe : count ≤ 256)
    (hqSz : qBlob.size = 4 * m) (hmPos : 0 < m) (hmLe : m ≤ count) :
    RunsTo 26
      { ops := m2v2FnOps_68, ip := 0, codeSep := cs,
        stack := posBlob :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 26, codeSep := cs,
        stack := qBlob :: ByteArray.mk #[0x81] :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := .loop 25 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfc := fitsNum_small count (by omega)
  have hfm := fitsNum_small m (by omega)
  have hfq := fitsNum_small qBlob.size (by omega)
  have hmod : Int.tmod (Int.ofNat qBlob.size) (Int.ofNat 4) = Int.ofNat 0 := by
    rw [hqSz]; change Int.ofNat (4 * m % 4) = Int.ofNat 0; congr 1; omega
  have hrsh : Int.fdiv (Int.ofNat qBlob.size) (Int.ofNat (2 ^ 2)) = Int.ofNat m := by
    rw [hqSz]; have h4m : 4 * m = (4 * m - 1) + 1 := by omega
    rw [h4m]; change Int.ofNat ((4 * m - 1 + 1) / 4) = Int.ofNat m; congr 1; omega
  have hA : RunsTo 13
      { ops := m2v2FnOps_68, ip := 0, codeSep := cs,
        stack := posBlob :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply rt_size hact (by rw [fn68_size]; omega) (by rw [fn68_c0 0 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [fn68_size]; omega) (by rw [fn68_c0 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 2 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_numEqVerify hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 3 (by decide)]; rfl) (fitsNum_small posBlob.size (by omega)) hfc (by rw [hposSz])
    apply rt_toAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c0 4 (by decide)]; rfl)
    apply rt_size hact (by rw [fn68_size]; omega) (by rw [fn68_c0 5 (by decide)]; rfl)
    apply rt_dup hact (by rw [fn68_size]; omega) (by rw [fn68_c0 6 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [fn68_size]; omega) (by rw [fn68_c0 7 (by decide)]; rfl)
    apply rt_mod hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 8 (by decide)]; rfl) hfq (fitsNum_small 4 (by decide)) (by decide) (by rw [hmod]; exact fitsNum_small 0 (by decide))
    rw [hmod]
    apply rt_not hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 9 (by decide)]; rfl) (fitsNum_small 0 (by decide))
    rw [encodeNotInt_nat_sq 0]
    apply rt_verify hact (by rw [fn68_size]; omega) (by rw [fn68_c0 10 (by decide)]; rfl) (by decide)
    apply rt_smallInt 2 hact (by rw [fn68_size]; omega) (by rw [fn68_c0 11 (by decide)]; rfl)
    apply rt_rshift hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 12 (by decide)]; rfl) hfq (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _) (by rw [hrsh]; exact hfm)
    rw [hrsh]
    exact runsTo_refl _
  have hB : RunsTo 13
      { ops := m2v2FnOps_68, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 26, codeSep := cs,
        stack := qBlob :: ByteArray.mk #[0x81] :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := .loop 25 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hgt : decide (Int.ofNat m > Int.ofNat 0) = true := decide_eq_true (by change (m : Int) > 0; omega)
    have hle : decide (Int.ofNat m ≤ Int.ofNat count) = true := decide_eq_true (by change (m : Int) ≤ (count : Int); omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))) (by decide)
    apply rt_dup hact (by rw [fn68_size]; omega) (by rw [fn68_c0 13 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 14 (by decide)]; rfl) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_gt hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 15 (by decide)]; rfl) hfm (fitsNum_small 0 (by decide))
    rw [hgt]
    apply rt_verify hact (by rw [fn68_size]; omega) (by rw [fn68_c0 16 (by decide)]; rfl) (by decide)
    apply rt_dup hact (by rw [fn68_size]; omega) (by rw [fn68_c0 17 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [fn68_size]; omega) (by rw [fn68_c0 18 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 19 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_le hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 20 (by decide)]; rfl) hfm hfc
    rw [hle]
    apply rt_verify hact (by rw [fn68_size]; omega) (by rw [fn68_c0 21 (by decide)]; rfl) (by decide)
    apply rt_op1Negate hact (by rw [fn68_size]; omega) (by rw [fn68_c0 22 (by decide)]; rfl)
    apply rt_smallInt 2 hact (by rw [fn68_size]; omega) (by rw [fn68_c0 23 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c0 24 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    exact runsTo_begin _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c0 25 (by decide)]; rfl)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

set_option maxRecDepth 2000 in
private theorem fn68_sort_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (qBlob : ByteArray) (m : Nat) (rStk rAlt : List ByteArray)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 256)
    (hsort : ∀ i, i + 1 < m → readU32LE qBlob (4 * i) < readU32LE qBlob (4 * (i + 1)))
    (rem : Nat) (hrem1 : 1 ≤ rem) (hremLe : rem ≤ m) (prev : Int) (hfprev : FitsNum prev)
    (hprevLt : prev < Int.ofNat (readU32LE qBlob (4 * (m - rem)))) :
    RunsTo (15 * rem)
      { ops := m2v2FnOps_68, ip := 26, codeSep := cs,
        stack := qBlob.extract (4 * (m - rem)) (4 * m) :: encodeScriptNum prev :: rStk,
        altStack := rAlt, controlStack := .loop 25 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 41, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat (readU32LE qBlob (4 * (m - 1)))) :: rStk,
        altStack := rAlt, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 25 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction rem generalizing prev with
  | zero => omega
  | succ k ih =>
    let off := 4 * (m - (k + 1))
    let qRem := qBlob.extract off (4 * m)
    let q4 := qRem.extract 0 4
    let qTail := qRem.extract 4 qRem.size
    let val := readU32LE qBlob off
    have hqRemSz : qRem.size = 4 * (k + 1) := by rw [ba_size_extract qBlob off (4 * m) (by omega)]; omega
    have hq4Eq : q4 = qBlob.extract off (off + 4) := by
      have h := ba_extract_extract qBlob off (4 * m) 0 4 (by omega) (by omega)
      rw [show off + 0 = off by omega] at h; exact h
    have hqTailEq : qTail = qBlob.extract (4 * (m - k)) (4 * m) := by
      have h := ba_extract_extract qBlob off (4 * m) 4 (4 * k) (by omega) (by omega)
      rw [show off + 4 = 4 * (m - k) by omega, show 4 * (m - k) + 4 * k = 4 * m by omega] at h
      dsimp [qTail]; rw [hqRemSz, show 4 * (k + 1) = 4 + 4 * k by omega]; exact h
    have hqTailSz : qTail.size = 4 * k := by rw [hqTailEq, ba_size_extract qBlob _ (4 * m) (by omega)]; omega
    have hq4Sz : q4.size = 4 := by rw [hq4Eq, ba_size_extract qBlob off (off + 4) (by omega)]; omega
    have hdecVal : decodeScriptNum (q4 ++ ByteArray.mk #[0x00]) = Int.ofNat val := by
      have hz : ByteArray.mk #[0x00] = zeroByte := rfl
      rw [hz, decodeScriptNum_append_zero, hq4Eq]; rfl
    have hfVal : FitsNum (Int.ofNat val) := readU32LE_fitsNum_sq qBlob off
    have hgt : decide (Int.ofNat val > prev) = true := decide_eq_true (by omega)
    have hStep : RunsTo 14
        { ops := m2v2FnOps_68, ip := 26, codeSep := cs,
          stack := qRem :: encodeScriptNum prev :: rStk,
          altStack := rAlt, controlStack := .loop 25 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_68, ip := 40, codeSep := cs,
          stack := encodeBool (qTail.size == 0) :: qTail :: encodeScriptNum (Int.ofNat val) :: rStk,
          altStack := rAlt, controlStack := .loop 25 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))) (by decide)
      apply rt_smallInt 4 hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 26 (by decide)]; rfl)
      apply rt_split hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 27 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by omega)
      apply rt_swap hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 28 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 29 (by decide)]; rfl) (by decide) (by decide)
      apply rt_cat hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 30 (by decide)]; rfl) (by rw [ba_size_append_sq, hq4Sz]; decide)
      apply rt_bin2num hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 31 (by decide)]; rfl) (by rw [ba_size_append_sq, hq4Sz]; decide) (by rw [hdecVal]; exact hfVal)
      rw [hdecVal]
      apply rt_dup hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 32 (by decide)]; rfl)
      apply rt_smallInt 3 hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 33 (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 34 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_gt hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 35 (by decide)]; rfl) hfVal hfprev
      rw [hgt]
      apply rt_verify hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 36 (by decide)]; rfl) (by decide)
      apply rt_swap hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 37 (by decide)]; rfl)
      apply rt_size hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 38 (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [fn68_size]; omega) (by rw [fn68_c0 39 (by decide)]; rfl) (fitsNum_small qTail.size (by omega))
      rw [encodeNotInt_nat_sq]
      exact runsTo_refl _
    cases k with
    | zero =>
      have htEmpty : qTail = ByteArray.empty := ba_empty_of_size_zero_sq hqTailSz
      have hbeq : (qTail.size == 0) = true := by rw [hqTailSz]; rfl
      rw [hbeq, htEmpty] at hStep
      refine rt_cast_cost (c1 := 14 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 25 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c1 40 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    | succ k' =>
      have hbeq : (qTail.size == 0) = false := by rw [hqTailSz]; simp [BEq.beq]
      rw [hbeq, hqTailEq] at hStep
      have hltNext : Int.ofNat val < Int.ofNat (readU32LE qBlob (4 * (m - (k' + 1)))) := by
        apply Int.ofNat_lt.mpr
        have h := hsort (m - (k' + 1 + 1)) (by omega)
        rw [show m - (k' + 1 + 1) + 1 = m - (k' + 1) by omega] at h
        exact h
      have hrec := ih (by omega) (by omega) (Int.ofNat val) hfVal hltNext
      refine rt_cast_cost (c1 := 14 + 1 + 15 * (k' + 1)) (by omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 25 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c1 40 (by decide) (by decide)]; rfl) rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn68_between (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m lastVal : Nat) (rest altOut : List ByteArray)
    (hdomLt : domSize < 2 ^ 31) (hlastLt : lastVal < domSize) :
    RunsTo 12
      { ops := m2v2FnOps_68, ip := 41, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat lastVal) :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 53, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat 0) :: encodeNat4_sq 0 :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := .loop 52 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfdom : FitsNum (Int.ofNat domSize) := fitsNum_of_natAbs_lt _ 5 (by decide) (by change domSize < 256 ^ 5; omega)
  have hflast : FitsNum (Int.ofNat lastVal) := fitsNum_of_natAbs_lt _ 5 (by decide) (by change lastVal < 256 ^ 5; omega)
  have hlt : decide (Int.ofNat lastVal < Int.ofNat domSize) = true := decide_eq_true (by change (lastVal : Int) < (domSize : Int); omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))) (by decide)
  apply rt_drop hact (by rw [fn68_size]; omega) (by rw [fn68_c1 41 (by decide) (by decide)]; rfl)
  apply rt_smallInt 3 hact (by rw [fn68_size]; omega) (by rw [fn68_c1 42 (by decide) (by decide)]; rfl)
  apply rt_pick hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c1 43 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_lt hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c1 44 (by decide) (by decide)]; rfl) hflast hfdom
  rw [hlt]
  apply rt_verify hact (by rw [fn68_size]; omega) (by rw [fn68_c1 45 (by decide) (by decide)]; rfl) (by decide)
  apply rt_smallInt 3 hact (by rw [fn68_size]; omega) (by rw [fn68_c1 46 (by decide) (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c1 47 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (by rw [fn68_size]; omega) (by rw [fn68_c1 48 (by decide) (by decide)]; rfl)
  apply rt_push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]) hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c1 49 (by decide) (by decide)]; rfl) (by decide) (by decide)
  rw [← encodeNat4_sq_zero]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c1 50 (by decide) (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c1 51 (by decide) (by decide)]; rfl) (by decide) (by decide)
  exact runsTo_begin _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c1 52 (by decide) (by decide)]; rfl)

set_option maxRecDepth 2000 in
private theorem fn68_inner_if_true (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob h32 : ByteArray) (count domSize m blk slot j mask : Nat) (rest altOut : List ByteArray)
    (hdomPos : 0 < domSize) (hdomLt : domSize < 2 ^ 31)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 30) (hposSz : posBlob.size = count) (_hcountLe : count ≤ 256)
    (hh32Sz : h32.size = 32) (hslot : slot < 8) (hj : j < count)
    (hpLt : (posBlob.data.getD j 0).toNat < m)
    (hqEq : readU32LE qBlob (4 * (posBlob.data.getD j 0).toNat) = readU32LE h32 (4 * slot) % domSize) :
    let p := (posBlob.data.getD j 0).toNat
    let hRem := h32.extract (4 * slot) 32
    let hRem' := h32.extract (4 * (slot + 1)) 32
    let posRem := posBlob.extract j count
    let posRem' := posBlob.extract (j + 1) count
    RunsTo 61
      { ops := m2v2FnOps_68, ip := 66, codeSep := cs,
        stack := hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 127, codeSep := cs,
        stack := encodeBool (hRem'.size == 0) :: hRem' :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4_sq ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let p := (posBlob.data.getD j 0).toNat
  let hRem := h32.extract (4 * slot) 32
  let hRem' := h32.extract (4 * (slot + 1)) 32
  let posRem := posBlob.extract j count
  let posRem' := posBlob.extract (j + 1) count
  let p1 := posRem.extract 0 1
  let w4 := hRem.extract 0 4
  let u := readU32LE h32 (4 * slot)
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have hposRemSz : posRem.size = count - j := by rw [ba_size_extract posBlob j count (by omega)]; omega
  have hposRem'Eq : posRem.extract 1 posRem.size = posRem' := by
    have h := ba_extract_extract posBlob j count 1 (count - (j + 1)) (by omega) (by omega)
    rw [show j + 1 + (count - (j + 1)) = count by omega] at h
    dsimp [posRem']; rw [hposRemSz, show count - j = 1 + (count - (j + 1)) by omega]; exact h
  have hp1Eq : p1 = posBlob.extract j (j + 1) := by
    have h := ba_extract_extract posBlob j count 0 1 (by omega) (by omega)
    rw [show j + 0 = j by omega] at h; exact h
  have hp1Sz : p1.size = 1 := by rw [hp1Eq, ba_size_extract posBlob j (j + 1) (by omega)]; omega
  have hdecP : decodeScriptNum (p1 ++ ByteArray.mk #[0x00]) = Int.ofNat p := by
    rw [hp1Eq]; exact ba_extract1_decode_sq posBlob j (by omega)
  have hfp : FitsNum (Int.ofNat p) := fitsNum_small p (by omega)
  have hfm : FitsNum (Int.ofNat m) := fitsNum_small m (by omega)
  have hfdom : FitsNum (Int.ofNat domSize) := fitsNum_of_natAbs_lt _ 5 (by decide) (by change domSize < 256 ^ 5; omega)
  have hhRemSz : hRem.size = 32 - 4 * slot := by rw [ba_size_extract h32 (4 * slot) 32 (by omega)]; omega
  have hhRem'Eq : hRem.extract 4 hRem.size = hRem' := by
    have h := ba_extract_extract h32 (4 * slot) 32 4 (32 - 4 * (slot + 1)) (by omega) (by omega)
    rw [show 4 * slot + 4 = 4 * (slot + 1) by omega, show 4 * (slot + 1) + (32 - 4 * (slot + 1)) = 32 by omega] at h
    dsimp [hRem']; rw [hhRemSz, show 32 - 4 * slot = 4 + (32 - 4 * (slot + 1)) by omega]; exact h
  have hhRem'Sz : hRem'.size = 32 - 4 * (slot + 1) := by rw [ba_size_extract h32 (4 * (slot + 1)) 32 (by omega)]; omega
  have hw4Eq : w4 = h32.extract (4 * slot) (4 * slot + 4) := by
    have h := ba_extract_extract h32 (4 * slot) 32 0 4 (by omega) (by omega)
    rw [show 4 * slot + 0 = 4 * slot by omega] at h; exact h
  have hw4Sz : w4.size = 4 := by rw [hw4Eq, ba_size_extract h32 (4 * slot) (4 * slot + 4) (by omega)]; omega
  have hdecU : decodeScriptNum (w4 ++ ByteArray.mk #[0x00]) = Int.ofNat u := by
    have hz : ByteArray.mk #[0x00] = zeroByte := rfl
    rw [hz, decodeScriptNum_append_zero, hw4Eq]; rfl
  have hfu : FitsNum (Int.ofNat u) := readU32LE_fitsNum_sq h32 (4 * slot)
  have htbPos : toBool (encodeScriptNum (Int.ofNat posRem.size)) = true := by
    have hne : Int.ofNat posRem.size ≠ 0 := by change (posRem.size : Int) ≠ 0; omega
    exact (toBool_encode_iff (Int.ofNat posRem.size)).mpr hne
  -- Chunk A (ip 66..70, cost 4): FROMALTSTACK, FROMALTSTACK, SIZE, IF (true)
  have hA : RunsTo 4
      { ops := m2v2FnOps_68, ip := 66, codeSep := cs,
        stack := hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 70, codeSep := cs,
        stack := posRem :: h32 :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 1))) (by decide)
    apply rt_fromAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c1 66 (by decide) (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c1 67 (by decide) (by decide)]; rfl)
    apply rt_size hact (by rw [fn68_size]; omega) (by rw [fn68_c1 68 (by decide) (by decide)]; rfl)
    have hif := runsTo_if_enter
      { ops := m2v2FnOps_68, ip := 69, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat posRem.size) :: posRem :: h32 :: hRem :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4_sq mask :: encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat posRem.size)) _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c1 69 (by decide) (by decide)]; rfl) rfl
    rw [htbPos] at hif; exact hif
  -- Chunk B (ip 70..83, cost 13): pop p, stash posRem' & h32 back to altStack, verify p < m
  have hB : RunsTo 13
      { ops := m2v2FnOps_68, ip := 70, codeSep := cs,
        stack := posRem :: h32 :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 83, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat p) :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hlt : decide (Int.ofNat p < Int.ofNat m) = true := decide_eq_true (by change (p : Int) < (m : Int); omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply rt_smallInt 1 hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 70 (by decide) (by decide)]; rfl)
    apply rt_split hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 71 (by decide) (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by omega)
    rw [hposRem'Eq]
    apply rt_toAlt hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 72 (by decide) (by decide)]; rfl)
    apply rt_swap hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 73 (by decide) (by decide)]; rfl)
    apply rt_toAlt hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 74 (by decide) (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 75 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 76 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, hp1Sz]; decide)
    apply rt_bin2num hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 77 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, hp1Sz]; decide) (by rw [hdecP]; exact hfp)
    rw [hdecP]
    apply rt_dup hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 78 (by decide) (by decide)]; rfl)
    apply rt_smallInt 5 hactT (by rw [fn68_size]; omega) (by rw [fn68_c1 79 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 80 (by decide) (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_lt hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 81 (by decide) (by decide)]; rfl) hfp hfm
    rw [hlt]
    apply rt_verify hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 82 (by decide) (by decide)]; rfl) (by decide)
    exact runsTo_refl _
  -- Chunk C (ip 83..93, cost 10): pop w4 from hRem, compute u % domSize
  have hC : RunsTo 10
      { ops := m2v2FnOps_68, ip := 83, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat p) :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 93, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (u % domSize)) :: hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hmod : Int.tmod (Int.ofNat u) (Int.ofNat domSize) = Int.ofNat (u % domSize) := rfl
    have hfumod : FitsNum (Int.ofNat (u % domSize)) :=
      fitsNum_of_natAbs_lt _ 5 (by decide) (by have : u % domSize < domSize := Nat.mod_lt _ hdomPos; change u % domSize < 256 ^ 5; omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) (by decide)
    apply rt_swap hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 83 (by decide) (by decide)]; rfl)
    apply rt_smallInt 4 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 84 (by decide) (by decide)]; rfl)
    apply rt_split hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 85 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by omega)
    rw [hhRem'Eq]
    apply rt_swap hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 86 (by decide) (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 87 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 88 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, hw4Sz]; decide)
    apply rt_bin2num hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 89 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, hw4Sz]; decide) (by rw [hdecU]; exact hfu)
    rw [hdecU]
    apply rt_smallInt 7 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 90 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 91 (by decide) (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
    apply rt_mod hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 92 (by decide) (by decide)]; rfl) hfu hfdom (by change (domSize : Int) ≠ 0; omega) (by rw [hmod]; exact hfumod)
    rw [hmod]
    exact runsTo_refl _
  -- Chunk D (ip 93..108, cost 15): lookup qBlob[4*p..4*p+4] and verify equal to u % domSize
  have hD : RunsTo 15
      { ops := m2v2FnOps_68, ip := 93, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (u % domSize)) :: hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 108, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h4p : Int.ofNat p * Int.ofNat (2 ^ 2) = Int.ofNat (4 * p) := by
      change Int.ofNat (p * 4) = Int.ofNat (4 * p); rw [Nat.mul_comm]
    let qSlice := qBlob.extract (4 * p) qBlob.size
    let qEntry := qSlice.extract 0 4
    have hqSliceSz : qSlice.size = qBlob.size - 4 * p := by rw [ba_size_extract qBlob (4 * p) qBlob.size (by omega)]; omega
    have hqEntryEq : qEntry = qBlob.extract (4 * p) (4 * p + 4) := by
      have h := ba_extract_extract qBlob (4 * p) qBlob.size 0 4 (by omega) (by omega)
      rw [show 4 * p + 0 = 4 * p by omega] at h; exact h
    have hqEntrySz : qEntry.size = 4 := by rw [hqEntryEq, ba_size_extract qBlob (4 * p) (4 * p + 4) (by omega)]; omega
    have hdecQ : decodeScriptNum (qEntry ++ ByteArray.mk #[0x00]) = Int.ofNat (readU32LE qBlob (4 * p)) := by
      have hz : ByteArray.mk #[0x00] = zeroByte := rfl
      rw [hz, decodeScriptNum_append_zero, hqEntryEq]; rfl
    have hfQ := readU32LE_fitsNum_sq qBlob (4 * p)
    have hfumod : FitsNum (Int.ofNat (u % domSize)) :=
      fitsNum_of_natAbs_lt _ 5 (by decide) (by have : u % domSize < domSize := Nat.mod_lt _ hdomPos; change u % domSize < 256 ^ 5; omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_smallInt 6 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 93 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 94 (by decide) (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 3 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 95 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 96 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 2 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 97 (by decide) (by decide)]; rfl)
    apply rt_lshift hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 98 (by decide) (by decide)]; rfl) hfp (fitsNum_small 2 (by decide)) (by decide) (by rw [h4p]; exact fitsNum_small (4 * p) (by omega))
    rw [h4p]
    apply rt_split hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 99 (by decide) (by decide)]; rfl) (fitsNum_small (4 * p) (by omega)) (by omega)
    apply rt_nip hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 100 (by decide) (by decide)]; rfl)
    apply rt_smallInt 4 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 101 (by decide) (by decide)]; rfl)
    apply rt_split hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 102 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by change 4 ≤ qSlice.size; omega)
    apply rt_drop hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 103 (by decide) (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 104 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 105 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, hqEntrySz]; decide)
    apply rt_bin2num hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 106 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, hqEntrySz]; decide) (by rw [hdecQ]; exact hfQ)
    rw [hdecQ]
    apply rt_numEqVerify hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 107 (by decide) (by decide)]; rfl) hfumod hfQ (by exact congrArg Int.ofNat hqEq.symm)
    exact runsTo_refl _
  -- Chunk E (ip 108..127, cost 19): OR bit (1 <<< p) into mask, ELSE + skip 4 + ENDIF + SIZE NOT
  have hE : RunsTo 19
      { ops := m2v2FnOps_68, ip := 108, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 127, codeSep := cs,
        stack := encodeBool (hRem'.size == 0) :: hRem' :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4_sq ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hpowEq : Int.ofNat 1 * Int.ofNat (2 ^ p) = Int.ofNat (1 <<< p) := by
      rw [Nat.shiftLeft_eq]; change Int.ofNat (1 * 2 ^ p) = Int.ofNat (1 * 2 ^ p); rfl
    have hbitLt : 1 <<< p < 128 * 256 ^ 3 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h1 : 2 ^ p ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ 29 < 128 * 256 ^ 3 := by decide
      omega
    have hlim5 : 128 * 256 ^ 3 < 256 ^ 5 := by decide
    have hfbit : FitsNum (Int.ofNat (1 <<< p)) :=
      fitsNum_of_natAbs_lt _ 5 (by decide) (by change 1 <<< p < 256 ^ 5; omega)
    have hpad := padScriptNum_ofNat_lt_fixed 3 (1 <<< p) hbitLt
    have hE1 : RunsTo 11
        { ops := m2v2FnOps_68, ip := 108, codeSep := cs,
          stack := hRem' :: encodeScriptNum (Int.ofNat p) ::
                   encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_68, ip := 119, codeSep := cs,
          stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq ((1 <<< p) ||| mask) ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
      apply rt_swap hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 108 (by decide) (by decide)]; rfl)
      apply rt_smallInt 1 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 109 (by decide) (by decide)]; rfl)
      apply rt_swap hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 110 (by decide) (by decide)]; rfl)
      apply rt_lshift hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 111 (by decide) (by decide)]; rfl) (fitsNum_small 1 (by decide)) hfp (by omega) (by rw [hpowEq]; exact hfbit)
      rw [hpowEq]
      apply rt_smallInt 4 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 112 (by decide) (by decide)]; rfl)
      apply rt_num2bin hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 113 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by decide) hfbit hpad
      apply rt_smallInt 3 hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 114 (by decide) (by decide)]; rfl)
      apply rt_roll hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 115 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_or hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 116 (by decide) (by decide)]; rfl) (zipBytes_or_encodeNat4_sq (1 <<< p) mask)
      apply rt_rot hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 117 (by decide) (by decide)]; rfl)
      apply rt_rot hactT (by rw [fn68_size]; omega) (by rw [fn68_c2 118 (by decide) (by decide)]; rfl)
      exact runsTo_refl _
    have hElse := runsTo_else
      { ops := m2v2FnOps_68, ip := 119, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c2 119 (by decide) (by decide)]; rfl) rfl
    dsimp only at hElse; rw [show (!true) = false by decide, show 119 + 1 = 120 by decide] at hElse
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_68, ip := 120, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      4 rfl rfl (by dsimp only; rw [fn68_size]; omega) (fun k hk => fn68_else_nonctrl k hk)
    dsimp only at hSkip; rw [show 120 + 4 = 124 by decide] at hSkip
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_68, ip := 124, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posRem' :: altOut, controlStack := .cond false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 124 (by decide) (by decide)]; rfl) rfl
    dsimp only at hEnd; rw [show 124 + 1 = 125 by decide] at hEnd
    have hPost : RunsTo 2
        { ops := m2v2FnOps_68, ip := 125, codeSep := cs,
          stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq ((1 <<< p) ||| mask) ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := h32 :: posRem' :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_68, ip := 127, codeSep := cs,
          stack := encodeBool (hRem'.size == 0) :: hRem' :: encodeScriptNum (Int.ofNat blk) ::
                   encodeNat4_sq ((1 <<< p) ||| mask) ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := h32 :: posRem' :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
      apply rt_size hact (by rw [fn68_size]; omega) (by rw [fn68_c3 125 (by decide) (by decide)]; rfl)
      apply rt_not hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 126 (by decide) (by decide)]; rfl) (fitsNum_small hRem'.size (by omega))
      rw [encodeNotInt_nat_sq]
      exact runsTo_refl _
    exact rt_cast_cost (c1 := 11 + 1 + 4 + 1 + 2) (c2 := 19) (by decide)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hE1 hElse) hSkip) hEnd) hPost)
  exact rt_cast_cost (c1 := 4 + 13 + 10 + 15 + 19) (c2 := 61) (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) hD) hE)

set_option maxRecDepth 2000 in
private theorem fn68_inner_if_false (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (h32 hRem : ByteArray) (rStk altOut : List ByteArray) :
    RunsTo 61
      { ops := m2v2FnOps_68, ip := 66, codeSep := cs, stack := hRem :: rStk,
        altStack := h32 :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 127, codeSep := cs, stack := encodeBool true :: ByteArray.empty :: rStk,
        altStack := h32 :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have hA : RunsTo 4
      { ops := m2v2FnOps_68, ip := 66, codeSep := cs, stack := hRem :: rStk,
        altStack := h32 :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 70, codeSep := cs, stack := ByteArray.empty :: h32 :: hRem :: rStk,
        altStack := altOut, controlStack := .cond false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 1))) (by decide)
    apply rt_fromAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c1 66 (by decide) (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c1 67 (by decide) (by decide)]; rfl)
    apply rt_size hact (by rw [fn68_size]; omega) (by rw [fn68_c1 68 (by decide) (by decide)]; rfl)
    have hif := runsTo_if_enter
      { ops := m2v2FnOps_68, ip := 69, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat ByteArray.empty.size) :: ByteArray.empty :: h32 :: hRem :: rStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat ByteArray.empty.size)) _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c1 69 (by decide) (by decide)]; rfl) rfl
    have htb : toBool (encodeScriptNum (Int.ofNat ByteArray.empty.size)) = false := by decide
    rw [htb] at hif; exact hif
  have hSkip := runsTo_skip_inactive
    { ops := m2v2FnOps_68, ip := 70, codeSep := cs, stack := ByteArray.empty :: h32 :: hRem :: rStk,
      altStack := altOut, controlStack := .cond false :: ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    49 rfl rfl (by dsimp only; rw [fn68_size]; omega) (fun k hk => fn68_then_nonctrl k hk)
  dsimp only at hSkip; rw [show 70 + 49 = 119 by decide] at hSkip
  have hElse := runsTo_else
    { ops := m2v2FnOps_68, ip := 119, codeSep := cs, stack := ByteArray.empty :: h32 :: hRem :: rStk,
      altStack := altOut, controlStack := .cond false :: ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    false ctrl rfl (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c2 119 (by decide) (by decide)]; rfl) rfl
  dsimp only at hElse; rw [show (!false) = true by decide, show 119 + 1 = 120 by decide] at hElse
  have hBody : RunsTo 4
      { ops := m2v2FnOps_68, ip := 120, codeSep := cs, stack := ByteArray.empty :: h32 :: hRem :: rStk,
        altStack := altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 124, codeSep := cs, stack := ByteArray.empty :: rStk,
        altStack := h32 :: ByteArray.empty :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_toAlt hactT (by rw [fn68_size]; omega) (by rw [fn68_c3 120 (by decide) (by decide)]; rfl)
    apply rt_toAlt hactT (by rw [fn68_size]; omega) (by rw [fn68_c3 121 (by decide) (by decide)]; rfl)
    apply rt_drop hactT (by rw [fn68_size]; omega) (by rw [fn68_c3 122 (by decide) (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hactT (by rw [fn68_size]; omega) (by rw [fn68_c3 123 (by decide) (by decide)]; rfl) (by decide) (by decide)
    exact runsTo_refl _
  have hEnd := runsTo_endif
    { ops := m2v2FnOps_68, ip := 124, codeSep := cs, stack := ByteArray.empty :: rStk,
      altStack := h32 :: ByteArray.empty :: altOut, controlStack := .cond true :: ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    true ctrl rfl (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 124 (by decide) (by decide)]; rfl) rfl
  dsimp only at hEnd; rw [show 124 + 1 = 125 by decide] at hEnd
  have hPost : RunsTo 2
      { ops := m2v2FnOps_68, ip := 125, codeSep := cs, stack := ByteArray.empty :: rStk,
        altStack := h32 :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 127, codeSep := cs, stack := encodeBool true :: ByteArray.empty :: rStk,
        altStack := h32 :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_size hact (by rw [fn68_size]; omega) (by rw [fn68_c3 125 (by decide) (by decide)]; rfl)
    apply rt_not hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 126 (by decide) (by decide)]; rfl) (fitsNum_small ByteArray.empty.size (by decide))
    rw [encodeNotInt_nat_sq]
    exact runsTo_refl _
  exact rt_cast_cost (c1 := 4 + 49 + 1 + 4 + 1 + 2) (c2 := 61) (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hSkip) hElse) hBody) hEnd) hPost)

set_option maxRecDepth 2000 in
private theorem fn68_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m blk : Nat) (rest altOut : List ByteArray)
    (hdomPos : 0 < domSize) (hdomLt : domSize < 2 ^ 31)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 30) (hposSz : posBlob.size = count) (_hcountLe : count ≤ 256)
    (hmatch : ∀ j < count,
      let p := (posBlob.data.getD j 0).toNat
      p < m ∧ readU32LE qBlob (4 * p) = readU32LE (sqzQBlockHash st (j / 8)) (4 * (j % 8)) % domSize)
    (remSlots : Nat) (hrem1 : 1 ≤ remSlots) (hrem8 : remSlots ≤ 8)
    (j mask : Nat) (hjLe : j ≤ count) (hjBlk : j = 8 * blk + (8 - remSlots)) :
    let h32 := sqzQBlockHash st blk
    let consumed := min (count - j) remSlots
    let iters := if count - j ≥ remSlots then remSlots else (count - j) + 1
    RunsTo (62 * iters)
      { ops := m2v2FnOps_68, ip := 66, codeSep := cs,
        stack := h32.extract (4 * (8 - remSlots)) 32 :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posBlob.extract j count :: altOut,
        controlStack := .loop 65 false :: .loop 52 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 128, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4_sq (mask ||| sqzQBitmask (posBlob.extract j (j + consumed)).data.toList) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := h32 :: posBlob.extract (j + consumed) count :: altOut,
        controlStack := .loop 52 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 52 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 65 false :: .loop 52 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hh32Sz : (sqzQBlockHash st blk).size = 32 := sha256_size _
  induction remSlots generalizing j mask with
  | zero => omega
  | succ s ih =>
    by_cases hlt : j < count
    · have hdiv : j / 8 = blk := by omega
      have hmod : j % 8 = 8 - (s + 1) := by omega
      have ⟨hpLt, hqEq0⟩ := hmatch j hlt
      rw [hdiv, hmod] at hqEq0
      let p := (posBlob.data.getD j 0).toNat
      have hStep := fn68_inner_if_true tx idx cfg fnOut hcfg cs (.loop 65 false :: .loop 52 false :: ctrl)
        hact2 st qBlob posBlob (sqzQBlockHash st blk) count domSize m blk (8 - (s + 1)) j mask rest altOut
        hdomPos hdomLt hqSz hmLe hposSz _hcountLe hh32Sz (by omega) hlt hpLt hqEq0
      cases s with
      | zero =>
        dsimp only at hStep
        rw [show 8 - (0 + 1) = 7 by decide] at hStep ⊢
        rw [show 4 * (7 + 1) = 32 by decide] at hStep
        have hh32E : (sqzQBlockHash st blk).extract 32 32 = ByteArray.empty :=
          ba_empty_of_size_zero_sq (by rw [ba_size_extract _ 32 32 (by decide)]; omega)
        rw [hh32E] at hStep
        have hconsEq : min (count - j) 1 = 1 := by omega
        have hitEq : (if count - j ≥ 1 then 1 else count - j + 1) = 1 := by split <;> omega
        have hmaskEq : mask ||| sqzQBitmask (posBlob.extract j (j + 1)).data.toList = (1 <<< p) ||| mask := by
          rw [ba_extract_toList_cons_sq posBlob j (j + 1) (by omega) (by omega)]
          have hemp : (posBlob.extract (j + 1) (j + 1)).data.toList = [] :=
            List.eq_nil_of_length_eq_zero (by change (posBlob.extract (j + 1) (j + 1)).size = 0; rw [ba_size_extract _ _ _ (by omega)]; omega)
          rw [hemp]; simp only [sqzQBitmask, Nat.or_zero]; exact Nat.or_comm mask (1 <<< p)
        dsimp only
        rw [hconsEq, hitEq, hmaskEq]
        refine rt_cast_cost (c1 := 61 + 1) (by decide) (runsTo_trans hStep ?_)
        exact runsTo_until_exit _ 65 (.loop 52 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 127 (by decide) (by decide)]; rfl) rfl rfl (by decide)
      | succ s' =>
        have hnextOff : 8 - (s' + 1 + 1) + 1 = 8 - (s' + 1) := by omega
        have hhRem'Sz : ((sqzQBlockHash st blk).extract (4 * (8 - (s' + 1))) 32).size = 4 * (s' + 1) := by
          rw [ba_size_extract _ _ 32 (by omega), hh32Sz]; omega
        have hbeq : (((sqzQBlockHash st blk).extract (4 * (8 - (s' + 1))) 32).size == 0) = false := by
          rw [hhRem'Sz]; simp [BEq.beq]
        dsimp only at hStep
        rw [hnextOff, hbeq] at hStep
        have hrec := ih (by omega) (by omega) (j + 1) ((1 <<< p) ||| mask) (by omega) (by omega)
        have hconsEq : min (count - j) (s' + 1 + 1) = 1 + min (count - (j + 1)) (s' + 1) := by omega
        have hitEq : (if count - j ≥ s' + 1 + 1 then s' + 1 + 1 else count - j + 1) =
                     1 + (if count - (j + 1) ≥ s' + 1 then s' + 1 else count - (j + 1) + 1) := by
          split <;> split <;> omega
        have hmaskEq : mask ||| sqzQBitmask (posBlob.extract j (j + min (count - j) (s' + 1 + 1))).data.toList =
            ((1 <<< p) ||| mask) ||| sqzQBitmask (posBlob.extract (j + 1) (j + 1 + min (count - (j + 1)) (s' + 1))).data.toList := by
          rw [hconsEq, ← Nat.add_assoc]
          rw [ba_extract_toList_cons_sq posBlob j (j + 1 + min (count - (j + 1)) (s' + 1)) (by omega) (by omega)]
          simp only [sqzQBitmask]
          rw [Nat.or_comm (1 <<< p) mask, Nat.or_assoc]
        dsimp only at hrec ⊢
        rw [hmaskEq, hconsEq, ← Nat.add_assoc, hitEq]
        refine rt_cast_cost (c1 := 61 + 1 + 62 * (if count - (j + 1) ≥ s' + 1 then s' + 1 else count - (j + 1) + 1))
          (by omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
        exact runsTo_until_continue _ 65 (.loop 52 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 127 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    · have hjEq : j = count := by omega
      have hposEmpty : posBlob.extract count count = ByteArray.empty :=
        ba_empty_of_size_zero_sq (by rw [ba_size_extract posBlob count count (by omega)]; omega)
      have hconsEq : min (count - count) (s + 1) = 0 := by omega
      have hitEq : (if count - count ≥ s + 1 then s + 1 else count - count + 1) = 1 := by split <;> omega
      have hmaskEq : mask ||| sqzQBitmask (posBlob.extract count (count + 0)).data.toList = mask := by
        rw [Nat.add_zero, hposEmpty]; simp [sqzQBitmask, show ByteArray.empty.data.toList = [] from rfl]
      dsimp only
      rw [hjEq, hconsEq, hitEq, hmaskEq]
      simp only [Nat.add_zero, hposEmpty]
      have hStep := fn68_inner_if_false tx idx cfg fnOut hcfg cs (.loop 65 false :: .loop 52 false :: ctrl)
        hact2 (sqzQBlockHash st blk) ((sqzQBlockHash st blk).extract (4 * (8 - (s + 1))) 32)
        (encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask :: encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest)
        altOut
      refine rt_cast_cost (c1 := 61 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit
        { ops := m2v2FnOps_68, ip := 127, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := sqzQBlockHash st blk :: ByteArray.empty :: altOut,
          controlStack := .loop 65 false :: .loop 52 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        65 (.loop 52 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 127 (by decide) (by decide)]; rfl) rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn68_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m : Nat) (rest altOut : List ByteArray)
    (hstSz : st.size ≤ 64) (hdomPos : 0 < domSize) (hdomLt : domSize < 2 ^ 31)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 30) (hposSz : posBlob.size = count) (_hcountLe : count ≤ 256)
    (hmatch : ∀ j < count,
      let p := (posBlob.data.getD j 0).toNat
      p < m ∧ readU32LE qBlob (4 * p) = readU32LE (sqzQBlockHash st (j / 8)) (4 * (j % 8)) % domSize)
    (nBlks blk mask : Nat) (prevH : ByteArray) (hn1 : 1 ≤ nBlks) (hblkPos : 8 * blk < count)
    (hnEq : nBlks = (count - 8 * blk + 7) / 8) :
    let remPos := count - 8 * blk
    RunsTo (22 * nBlks + 62 * (remPos + if remPos % 8 = 0 then 0 else 1))
      { ops := m2v2FnOps_68, ip := 53, codeSep := cs,
        stack := prevH :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posBlob.extract (8 * blk) count :: altOut,
        controlStack := .loop 52 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 137, codeSep := cs,
        stack := sqzQBlockHash st (blk + nBlks - 1) :: encodeScriptNum (Int.ofNat (blk + nBlks)) ::
                 encodeNat4_sq (mask ||| sqzQBitmask (posBlob.extract (8 * blk) count).data.toList) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 52 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction nBlks generalizing blk mask prevH with
  | zero => omega
  | succ k ih =>
    have hblkLt : blk < 128 := by omega
    have hfblk := fitsNum_small blk (by omega)
    have hpad1 : padScriptNum (encodeScriptNum (Int.ofNat blk)) 1 = some (ByteArray.mk #[UInt8.ofNat blk]) := by
      have h := padScriptNum_ofNat_lt_fixed 0 blk (by omega)
      simpa [encodeNatFixed, Nat.mod_eq_of_lt (by omega : blk < 256)] using h
    have hHead : RunsTo 13
        { ops := m2v2FnOps_68, ip := 53, codeSep := cs,
          stack := prevH :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posBlob.extract (8 * blk) count :: altOut,
          controlStack := .loop 52 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_68, ip := 66, codeSep := cs,
          stack := sqzQBlockHash st blk :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := sqzQBlockHash st blk :: posBlob.extract (8 * blk) count :: altOut,
          controlStack := .loop 65 false :: .loop 52 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))) (by decide)
      apply rt_drop hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 53 (by decide) (by decide)]; rfl)
      apply rt_smallInt 5 hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 54 (by decide) (by decide)]; rfl)
      apply rt_pick hcfg hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 55 (by decide) (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 2 hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 56 (by decide) (by decide)]; rfl)
      rw [encodeScriptNum_2_sq]
      apply rt_cat hcfg hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 57 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq]; change st.size + 1 ≤ 10000; omega)
      apply rt_over hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 58 (by decide) (by decide)]; rfl)
      apply rt_smallInt 1 hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 59 (by decide) (by decide)]; rfl)
      apply rt_num2bin hcfg hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 60 (by decide) (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by decide) hfblk hpad1
      apply rt_cat hcfg hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 61 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq]; change (st ++ ByteArray.mk #[0x02]).data.size + 1 ≤ 10000; rw [ba_size_append_sq]; change st.size + 1 + 1 ≤ 10000; omega)
      apply rt_sha256 hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 62 (by decide) (by decide)]; rfl)
      apply rt_dup hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 63 (by decide) (by decide)]; rfl)
      apply rt_toAlt hact1 (by rw [fn68_size]; omega) (by rw [fn68_c1 64 (by decide) (by decide)]; rfl)
      exact runsTo_begin _ rfl hact1 (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c1 65 (by decide) (by decide)]; rfl)
    have hIn := fn68_inner_loop tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m blk rest altOut
      hdomPos hdomLt hqSz hmLe hposSz _hcountLe hmatch 8 (by decide) (by decide) (8 * blk) mask (by omega) (by omega)
    have hh32Eq : (sqzQBlockHash st blk).extract (4 * (8 - 8)) 32 = sqzQBlockHash st blk := by
      have hsz : (sqzQBlockHash st blk).size = 32 := sha256_size _
      apply ba_ext; rw [ba_data_extract _ 0 32 (by decide)]
      apply Array.toList_inj.mp
      simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      exact List.take_of_length_le (by change (sqzQBlockHash st blk).size ≤ 32; omega)
    dsimp only at hIn
    rw [hh32Eq] at hIn
    let consumed := min (count - 8 * blk) 8
    let mask' := mask ||| sqzQBitmask (posBlob.extract (8 * blk) (8 * blk + consumed)).data.toList
    let posNext := posBlob.extract (8 * blk + consumed) count
    have hposNextSz : posNext.size = count - (8 * blk + consumed) := by
      rw [ba_size_extract posBlob (8 * blk + consumed) count (by omega)]; omega
    have hTrail : RunsTo 8
        { ops := m2v2FnOps_68, ip := 128, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum (Int.ofNat blk) :: encodeNat4_sq mask' ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := sqzQBlockHash st blk :: posNext :: altOut, controlStack := .loop 52 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_68, ip := 136, codeSep := cs,
          stack := encodeBool (posNext.size == 0) :: sqzQBlockHash st blk :: encodeScriptNum (Int.ofNat (blk + 1)) :: encodeNat4_sq mask' ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posNext :: altOut, controlStack := .loop 52 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have h1add : Int.ofNat blk + 1 = Int.ofNat (blk + 1) := rfl
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_drop hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 128 (by decide) (by decide)]; rfl)
      apply rt_1add hcfg hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 129 (by decide) (by decide)]; rfl) hfblk (by rw [h1add]; exact fitsNum_small (blk + 1) (by omega))
      rw [h1add]
      apply rt_fromAlt hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 130 (by decide) (by decide)]; rfl)
      apply rt_fromAlt hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 131 (by decide) (by decide)]; rfl)
      apply rt_size hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 132 (by decide) (by decide)]; rfl)
      apply rt_not hcfg hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 133 (by decide) (by decide)]; rfl) (fitsNum_small posNext.size (by omega))
      rw [encodeNotInt_nat_sq]
      apply rt_swap hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 134 (by decide) (by decide)]; rfl)
      apply rt_toAlt hact1 (by rw [fn68_size]; omega) (by rw [fn68_c3 135 (by decide) (by decide)]; rfl)
      exact runsTo_refl _
    cases k with
    | zero =>
      have hremLe8 : count - 8 * blk ≤ 8 := by omega
      have hconsEq : 8 * blk + consumed = count := by dsimp [consumed]; omega
      have hposEmpty : posNext = ByteArray.empty := ba_empty_of_size_zero_sq (by rw [hposNextSz]; omega)
      have hbeq : (posNext.size == 0) = true := by rw [hposNextSz, hconsEq, Nat.sub_self]; rfl
      have hstep := runsTo_trans (runsTo_trans hHead hIn) hTrail
      rw [hbeq] at hstep
      have hmaskFin : mask' = mask ||| sqzQBitmask (posBlob.extract (8 * blk) count).data.toList := by
        dsimp [mask']; rw [hconsEq]
      have hitEq : (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) =
                   (count - 8 * blk) + (if (count - 8 * blk) % 8 = 0 then 0 else 1) := by
        split <;> split <;> omega
      rw [hmaskFin, hposEmpty] at hstep
      have hidxEq : blk + (0 + 1) - 1 = blk := by omega
      dsimp only; rw [hidxEq]
      refine rt_cast_cost (c1 := 13 + 62 * (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) + 8 + 1)
        (by rw [hitEq]; omega) (runsTo_trans hstep ?_)
      exact runsTo_until_exit _ 52 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 136 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    | succ k' =>
      have hremGt8 : 8 < count - 8 * blk := by omega
      have hconsEq : consumed = 8 := by dsimp [consumed]; omega
      have hnextIdx : 8 * blk + consumed = 8 * (blk + 1) := by omega
      have hbeq : (posNext.size == 0) = false := by rw [hposNextSz]; simp [BEq.beq]; omega
      have hstep := runsTo_trans (runsTo_trans hHead hIn) hTrail
      rw [hbeq] at hstep
      have hposNextEq : posNext = posBlob.extract (8 * (blk + 1)) count := by dsimp [posNext]; rw [hnextIdx]
      rw [hposNextEq] at hstep
      have hrec := ih (blk + 1) mask' (sqzQBlockHash st blk) (by omega) (by omega) (by omega)
      have hmaskTot : mask' ||| sqzQBitmask (posBlob.extract (8 * (blk + 1)) count).data.toList =
          mask ||| sqzQBitmask (posBlob.extract (8 * blk) count).data.toList := by
        dsimp [mask']; rw [hnextIdx, Nat.or_assoc, ← sqzQBitmask_append_sq,
          ← ba_extract_toList_append_sq posBlob (8 * blk) (8 * (blk + 1)) count (by omega) (by omega) (by omega)]
      have hblkTot : blk + 1 + (k' + 1) = blk + (k' + 1 + 1) := by omega
      dsimp only at hrec ⊢
      rw [hmaskTot, hblkTot] at hrec
      have hitEq : (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) = 8 := by split <;> omega
      have hmodEq : (count - 8 * (blk + 1)) % 8 = (count - 8 * blk) % 8 := by
        rw [show count - 8 * blk = (count - 8 * (blk + 1)) + 8 by omega, Nat.add_mod_right]
      refine rt_cast_cost (c1 := 13 + 62 * (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) + 8 + 1 +
            (22 * (k' + 1) + 62 * (count - 8 * (blk + 1) + if (count - 8 * (blk + 1)) % 8 = 0 then 0 else 1)))
        (by rw [hitEq, hmodEq]; split <;> omega)
        (runsTo_trans (runsTo_trans hstep ?_) hrec)
      exact runsTo_until_continue _ 52 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [fn68_size]; omega) (by dsimp only; rw [fn68_c3 136 (by decide) (by decide)]; rfl) rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn68_epilogue (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob lastHash : ByteArray) (domSize m blkFinal maskVal : Nat) (rest altOut : List ByteArray)
    (hmPos : 0 < m) (hmLe : m ≤ 30) (hmaskEq : maskVal = 2 ^ m - 1) :
    RunsTo 15
      { ops := m2v2FnOps_68, ip := 137, codeSep := cs,
        stack := lastHash :: encodeScriptNum (Int.ofNat blkFinal) :: encodeNat4_sq maskVal ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_68, ip := 152, codeSep := cs,
        stack := lastHash :: rest, altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h2mLt : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hmLe
  have h2mPos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have hmaskLt : maskVal < 2 ^ 32 := by omega
  have hdecM := decodeScriptNum_encodeNat4_sq_zero maskVal hmaskLt
  have hfMask : FitsNum (Int.ofNat maskVal) :=
    fitsNum_of_natAbs_lt _ 5 (by decide) (by change maskVal < 256 ^ 5; omega)
  have hf2m : FitsNum (Int.ofNat (2 ^ m)) :=
    fitsNum_of_natAbs_lt _ 5 (by decide) (by change 2 ^ m < 256 ^ 5; omega)
  have h1mul : Int.ofNat 1 * Int.ofNat (2 ^ m) = Int.ofNat (2 ^ m) := Int.one_mul _
  have h1sub : Int.ofNat (2 ^ m) - 1 = Int.ofNat (2 ^ m - 1) := by simp only [Int.ofNat_eq_natCast]; omega
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
  apply rt_fromAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c3 137 (by decide) (by decide)]; rfl)
  apply rt_drop hact (by rw [fn68_size]; omega) (by rw [fn68_c3 138 (by decide) (by decide)]; rfl)
  apply rt_toAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c3 139 (by decide) (by decide)]; rfl)
  apply rt_drop hact (by rw [fn68_size]; omega) (by rw [fn68_c3 140 (by decide) (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 141 (by decide) (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 142 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, encodeNat4_sq_size]; decide)
  apply rt_bin2num hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 143 (by decide) (by decide)]; rfl) (by rw [ba_size_append_sq, encodeNat4_sq_size]; decide) (by rw [hdecM]; exact hfMask)
  rw [hdecM]
  apply rt_smallInt 1 hact (by rw [fn68_size]; omega) (by rw [fn68_c3 144 (by decide) (by decide)]; rfl)
  apply rt_rot hact (by rw [fn68_size]; omega) (by rw [fn68_c3 145 (by decide) (by decide)]; rfl)
  apply rt_lshift hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 146 (by decide) (by decide)]; rfl) (fitsNum_small 1 (by decide)) (fitsNum_small m (by omega)) (by omega) (by rw [h1mul]; exact hf2m)
  rw [h1mul]
  apply rt_1sub hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 147 (by decide) (by decide)]; rfl) hf2m (by rw [h1sub, ← hmaskEq]; exact hfMask)
  rw [h1sub]
  apply rt_numEqVerify hcfg hact (by rw [fn68_size]; omega) (by rw [fn68_c3 148 (by decide) (by decide)]; rfl) hfMask (by rw [← hmaskEq]; exact hfMask) (congrArg Int.ofNat hmaskEq)
  apply rt_2drop hact (by rw [fn68_size]; omega) (by rw [fn68_c3 149 (by decide) (by decide)]; rfl)
  apply rt_drop hact (by rw [fn68_size]; omega) (by rw [fn68_c3 150 (by decide) (by decide)]; rfl)
  apply rt_fromAlt hact (by rw [fn68_size]; omega) (by rw [fn68_c3 151 (by decide) (by decide)]; rfl)
  exact runsTo_refl _

/-- **Certified `m2v2FnBody_68` (`SQZ_Q_VERIFY`, 161 B, 152 ops, `id = 0x1c`):**
    verifies `sqzQVerifySpec st count domSize qBlob posBlob` — strict ascending order of `qBlob`
    (`0 < m ≤ min count 30`), `< domSize` upper bound, O(1) per-query Fiat-Shamir SHA-256 block match
    for all `j < count`, and exact bitmask coverage `sqzQBitmask posBlob = 2^m - 1`, and returns
    `sqzQBlockHash st ((count + 7) / 8 - 1)` on the stack! -/
theorem cert_m2v2_fn68_SQZ_Q_VERIFY :
    FnSpec m2v2FnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (st qBlob posBlob : ByteArray) (count domSize : Nat) (rest : List ByteArray),
        sqzQVerifySpec st count domSize qBlob posBlob ∧
        cost = 53 + 15 * (qBlob.size / 4) + 22 * ((count + 7) / 8) +
               62 * (count + if count % 8 = 0 then 0 else 1) ∧
        sin = posBlob :: qBlob :: encodeScriptNum (Int.ofNat domSize) ::
              encodeScriptNum (Int.ofNat count) :: st :: rest ∧
        sout = sqzQBlockHash st ((count + 7) / 8 - 1) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, st, qBlob, posBlob, count, domSize, rest, hspec, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  rcases hspec with ⟨hstSz, hcountPos, hcountLe, hdomPos, hdomLt, hposSz,
                     m, hmLeCount, hmLe30, ⟨hqSz, hmPos, hsort, hlastLt⟩, hmatch, hbitmask⟩
  have hmDiv : qBlob.size / 4 = m := by rw [hqSz]; omega
  have hP1 := fn68_phase1 tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m rest altOut
    hposSz hcountLe hqSz hmPos hmLeCount
  have hqFull : qBlob.extract (4 * (m - m)) (4 * m) = qBlob := by
    rw [Nat.sub_self, Nat.mul_zero, ← hqSz]
    apply ba_ext; rw [ba_data_extract qBlob 0 qBlob.size (Nat.zero_le _)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (Nat.le_refl _)
  have hP2 := fn68_sort_loop tx idx cfg fnOut hcfg cs ctrl hact qBlob m
    (encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) ::
     encodeScriptNum (Int.ofNat count) :: st :: rest)
    (posBlob :: altOut) hqSz (by omega) hsort m hmPos (Nat.le_refl m) (-1)
    (fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)) (by change (-1 : Int) < (readU32LE qBlob (4 * (m - m)) : Int); omega)
  rw [hqFull, encodeScriptNum_neg1_sq] at hP2
  have hP3 := fn68_between tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m
    (readU32LE qBlob (4 * (m - 1))) rest altOut hdomLt hlastLt
  have hposFull : posBlob.extract (8 * 0) count = posBlob := by
    rw [Nat.mul_zero, ← hposSz]
    apply ba_ext; rw [ba_data_extract posBlob 0 posBlob.size (Nat.zero_le _)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (Nat.le_refl _)
  have hP4 := fn68_outer_loop tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m rest altOut
    hstSz hdomPos hdomLt hqSz hmLe30 hposSz hcountLe hmatch ((count + 7) / 8) 0 0 ByteArray.empty
    (by omega) (by omega) (by omega)
  dsimp only at hP4
  rw [hposFull, Nat.zero_or, Nat.zero_add, Nat.mul_zero, Nat.sub_zero] at hP4
  have hP5 := fn68_epilogue tx idx cfg fnOut hcfg cs ctrl hact st qBlob
    (sqzQBlockHash st ((count + 7) / 8 - 1)) domSize m ((count + 7) / 8)
    (sqzQBitmask posBlob.data.toList) rest altOut hmPos hmLe30 hbitmask
  have hAll := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4) hP5
  rw [fn68_size]
  exact rt_cast_cost (by rw [hmDiv]; omega) hAll

end CashVM.WhirM2Blake3V2Cert
