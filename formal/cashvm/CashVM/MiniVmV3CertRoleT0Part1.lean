import CashVM.MiniVmV3CertHelpers
import CashVM.MiniVmV3CertBisim
import CashVM.MiniVmV3CertFinalEval
import CashVM.MiniVmV3Spec

/-!
# CashVM.MiniVmV3CertRoleT0Part1

Part 1 of direct zero-`sorry` Lean 4 bytecode certification of shipped `mv3FnBody_89`
(`ROLE_T0`, 245 ops, Inputs 2 & 3 of `minivm-v3`):
- O(log N) indexing `mv3Fn89_op_c0..c6`
- Shared constants & stack helpers
- Phases 1–5 (`ip = 0..140`): dual-shard checked zero-pad, `READ_HEAD_SHARED` (`@7568/7571`),
  height-19 `MERKLE_PRUNED`, `MK_POW` (`fn44`), `POW5` (`fn45`), and leaf/index pairing.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

theorem mv3FnOps_89_size : mv3FnOps_89.size = 245 := by
  simp [mv3FnOps_89, Array.size_append, mv3Fn_89__sz_t1_0, mv3Fn_89__sz_t1_1]

theorem ip89 (k : Nat) (hk : k < 245) : k < mv3FnOps_89.size := by
  rw [mv3FnOps_89_size]; exact hk

theorem mv3Fn89_op_c0 (i : Nat) (hi : i < 40) :
    mv3FnOps_89[i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c0[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t1_0]; omega)]
  unfold mv3Fn_89__t1_0; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t0_0]; omega)]
  unfold mv3Fn_89__t0_0; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_c0]; omega)]; rfl

theorem mv3Fn89_op_c1 (i : Nat) (hi : i < 40) :
    mv3FnOps_89[40 + i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c1[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t1_0]; omega)]
  unfold mv3Fn_89__t1_0; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t0_0]; omega)]
  unfold mv3Fn_89__t0_0; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_c0]; omega)]
  simp only [mv3Fn_89__sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn89_op_c2 (i : Nat) (hi : i < 40) :
    mv3FnOps_89[80 + i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c2[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t1_0]; omega)]
  unfold mv3Fn_89__t1_0; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_t0_0]; omega)]
  simp only [mv3Fn_89__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold mv3Fn_89__t0_1; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_c2]; omega)]; rfl

theorem mv3Fn89_op_c3 (i : Nat) (hi : i < 40) :
    mv3FnOps_89[120 + i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c3[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t1_0]; omega)]
  unfold mv3Fn_89__t1_0; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_t0_0]; omega)]
  simp only [mv3Fn_89__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_89__t0_1; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_c2]; omega)]
  simp only [mv3Fn_89__sz_c2, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn89_op_c4 (i : Nat) (hi : i < 40) :
    mv3FnOps_89[160 + i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c4[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_t1_0]; omega)]
  simp only [mv3Fn_89__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold mv3Fn_89__t1_1; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t0_2]; omega)]
  unfold mv3Fn_89__t0_2; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_c4]; omega)]; rfl

theorem mv3Fn89_op_c5 (i : Nat) (hi : i < 40) :
    mv3FnOps_89[200 + i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c5[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_t1_0]; omega)]
  simp only [mv3Fn_89__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_89__t1_1; rw [Array.getElem_append_left (by rw [mv3Fn_89__sz_t0_2]; omega)]
  unfold mv3Fn_89__t0_2; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_c4]; omega)]
  simp only [mv3Fn_89__sz_c4, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn89_op_c6 (i : Nat) (hi : i < 5) :
    mv3FnOps_89[240 + i]'(by rw [mv3FnOps_89_size]; omega) = mv3Fn_89__c6[i]'hi := by
  unfold mv3FnOps_89; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_t1_0]; omega)]
  simp only [mv3Fn_89__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_89__t1_1; rw [Array.getElem_append_right (by rw [mv3Fn_89__sz_t0_2]; omega)]
  simp only [mv3Fn_89__sz_t0_2, show 80 + i - 80 = i by omega]; rfl

theorem mv3_t0_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV3_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv3FnLookup_of_hasTable htbl hlk

theorem mv3_t0_enc_7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[0x07] := mv3_enc_small 7 (by decide) (by decide)
theorem mv3_t0_enc_9 : encodeScriptNum (Int.ofNat 9) = ByteArray.mk #[0x09] := mv3_enc_small 9 (by decide) (by decide)
theorem mv3_t0_enc_16 : encodeScriptNum (Int.ofNat 16) = ByteArray.mk #[0x10] := mv3_enc_small 16 (by decide) (by decide)

/-! ## Section 2: Shared Constants, Padding, Power-Table & Stack Helpers -/

theorem enc_4800 : encodeScriptNum (Int.ofNat 4800) = ByteArray.mk #[0xc0, 0x12] :=
  encodeScriptNum_of_pos_bytes 4800 [0xc0, 0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_4352 : encodeScriptNum (Int.ofNat 4352) = ByteArray.mk #[0x00, 0x11] :=
  encodeScriptNum_of_pos_bytes 4352 [0x00, 0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_776 : encodeScriptNum (Int.ofNat 776) = ByteArray.mk #[0x08, 0x03] :=
  encodeScriptNum_of_pos_bytes 776 [0x08, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_36 : encodeScriptNum (Int.ofNat 36) = ByteArray.mk #[0x24] :=
  encodeScriptNum_of_pos_bytes 36 [0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_528 : encodeScriptNum (Int.ofNat 528) = ByteArray.mk #[0x10, 0x02] :=
  encodeScriptNum_of_pos_bytes 528 [0x10, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_512 : encodeScriptNum (Int.ofNat 512) = ByteArray.mk #[0x00, 0x02] :=
  encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_19 : encodeScriptNum (Int.ofNat 19) = ByteArray.mk #[0x13] :=
  encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_144 : encodeScriptNum (Int.ofNat 144) = ByteArray.mk #[0x90, 0x00] :=
  encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_w25Inv :
    encodeScriptNum W25_INV = ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00] :=
  encodeScriptNum_of_pos_bytes 13843946492009319323 [0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_inv64 :
    encodeScriptNum INV_64 = ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00] :=
  encodeScriptNum_of_pos_bytes 18158513693329981441 [0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem enc_neg1 : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  apply ba_ext
  unfold encodeScriptNum encodeScriptNumBytes
  change (attachSign true (encodeNatLE 1)).toArray = #[0x81]
  have h1 : encodeNatLE 1 = [1] := by rw [encodeNatLE]; simp; rw [encodeNatLE]; rfl
  rw [h1]; decide

theorem encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

theorem padScriptNum_zero (n : Nat) :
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

theorem ba_size_append' (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

theorem ba_append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext
  simp only [ba_data_append, Array.append_assoc]

theorem ba_append_empty_left' (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext
  simp only [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  exact Array.empty_append

theorem ba_append_empty_right' (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext
  simp only [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  exact Array.append_empty

theorem encodeNatFixed_decodeNatLE_list : ∀ (n : Nat) (l : List UInt8),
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

theorem encodeNatFixed_decodeNatLE_ba (n : Nat) (bs : ByteArray) (h : bs.size = n) :
    ByteArray.mk (encodeNatFixed n (decodeNatLE bs.data.toList)).toArray = bs := by
  apply ba_ext
  apply Array.toList_inj.mp
  simp only [List.toList_toArray]
  exact encodeNatFixed_decodeNatLE_list n bs.data.toList h

theorem decodeScriptNum_encodeNatFixed_9 (x : Int) (hx : FpCanon x) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) = x := by
  have hlt : x.toNat < 256 ^ 8 := by
    have h1 := fpCanon_toNat_lt hx
    have h2 : PNat < 256 ^ 8 := by decide
    omega
  unfold decodeScriptNum
  simp only [List.toList_toArray]
  rw [decodeScriptNumBytes_encodeNatFixed 8 x.toNat (by omega)]
  exact ofNat_toNat_eq hx.1

theorem ba_extract_append_left_exact (a b : ByteArray) (s e : Nat) (hse : s ≤ e) (hle : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ba_ext
  rw [ba_data_extract (a ++ b) s e hse, ba_data_extract a s e hse]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  rw [List.drop_append_of_le_length (by change s ≤ a.size; omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; change e - s ≤ a.size - s; omega)]

theorem ba_extract_append_right_exact (a b : ByteArray) (s e : Nat)
    (hs : a.size ≤ s) (hse : s ≤ e) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ba_ext
  rw [ba_data_extract (a ++ b) s e hse, ba_data_extract b (s - a.size) (e - a.size) (by omega)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hsub : e - s = (e - a.size) - (s - a.size) := by omega
  rw [List.drop_append, List.drop_eq_nil_of_le (by change a.size ≤ s; exact hs), List.nil_append, hsub]; rfl

theorem ba_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ba_ext
  rw [ba_data_extract a 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_refl _)

theorem mkPowIter_step_props (m : Nat) (base : Int) (stride start : Nat) (tbl : ByteArray)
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

theorem mkPowWindow_isPowTable16 (base : Int) (stride : Nat) :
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

theorem mkPowTablesSpec_5_isPowTable16 (base : Int) (hbase : FpCanon base) :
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

theorem encodeScriptNum_pos_size_ne_zero (x : Int) (hx : 0 < x) :
    (encodeScriptNum x).data.size ≠ 0 := by
  intro h0
  have htb : toBool (encodeScriptNum x) = true := (toBool_encode_iff x).mpr (by omega)
  have hempty : (encodeScriptNum x).data.toList = [] := by
    cases h : (encodeScriptNum x).data.toList with
    | nil => rfl
    | cons _ _ =>
      have : (encodeScriptNum x).data.size = (encodeScriptNum x).data.toList.length := rfl
      rw [h, List.length_cons] at this
      exact absurd (h0.symm.trans this) (Nat.zero_ne_add_one _)
  unfold toBool at htb
  rw [hempty] at htb
  simp [toBoolBytes] at htb

theorem pack17_eq_horner (a : EF3) :
    a.c0 + (a.c1 + a.c2 * B136) * B136 = pack17 a := by
  unfold pack17
  have hB : B272 = B136 * B136 := by decide
  rw [hB, Int.add_mul, Int.mul_assoc, Int.add_assoc]

theorem fitsNum_mul_canon (x y : Int) (hx : FpCanon x) (hy : FpCanon y) :
    FitsNum (x * y) :=
  fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg hx.1 hy.1)
    (by
      have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by have := hx.2; omega) hy.1
      have h2 : (P - 1) * y ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by have := hy.2; omega) (by decide)
      have h3 : (P - 1) * (P - 1) < P * P := by decide
      omega) (by decide)

theorem fpCanon_of_emod (x : Int) : FpCanon (x % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem ef3_scale_canonical (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨fpCanon_of_emod _, fpCanon_of_emod _, fpCanon_of_emod _⟩

theorem list_getElem_append_right_exact {α : Type} (l1 : List α) (_l2 : List α) (h : l1.length = 14)
    (x : α) (r : List α) :
    (l1 ++ (x :: r))[14]? = some x := by
  rw [List.getElem?_append_right (by omega), h, Nat.sub_self]; rfl

theorem removeAt_append_right {α : Type} : ∀ (n : Nat) (l1 l2 : List α) (k : Nat)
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

theorem mv3_fn89_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (pad sibs leaves : ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hidx : idx < 2 ^ 31)
    (hsibLe : sibs.size ≤ if idx = 2 then 4800 else 4352)
    (hpad : pad = zeroBytes ((if idx = 2 then 4800 else 4352) - sibs.size)) :
    RunsTo 19
      { ops := mv3FnOps_89, ip := 0, codeSep := cs,
        stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let target : Nat := if idx = 2 then 4800 else 4352
  have hPre : RunsTo 7
      { ops := mv3FnOps_89, ip := 0, codeSep := cs,
        stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_depth hact (ip89 0 (by decide)) (by rw [mv3Fn89_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 3 hact (ip89 1 (by decide)) (by rw [mv3Fn89_op_c0 1 (by decide)]; rfl)
    apply rt_numEqVerify hcfg hact (ip89 2 (by decide)) (by rw [mv3Fn89_op_c0 2 (by decide)]; rfl)
      (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (ip89 3 (by decide)) (by rw [mv3Fn89_op_c0 3 (by decide)]; rfl) (by decide) (by decide)
    apply rt_inputIndex hact (ip89 4 (by decide)) (by rw [mv3Fn89_op_c0 4 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip89 5 (by decide)) (by rw [mv3Fn89_op_c0 5 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip89 6 (by decide)) (by rw [mv3Fn89_op_c0 6 (by decide)]; rfl)
      (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide))
    exact runsTo_refl _
  have hBranch : RunsTo 5
      { ops := mv3FnOps_89, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases h2 : idx = 2
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = true := by simp [h2]
      have ht : target = 4800 := by simp [target, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := mv3FnOps_89, ip := 7, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (ip89 7 (by decide)) (by rw [mv3Fn89_op_c0 7 (by decide)]; rfl) rfl
      have h8 := step1_push
        { ops := mv3FnOps_89, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0xc0, 0x12]) rfl hcfg hactT (ip89 8 (by decide)) (by rw [mv3Fn89_op_c0 8 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_4800] at h8
      have h9 := runsTo_else
        { ops := mv3FnOps_89, ip := 9, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip89 9 (by decide)) (by rw [mv3Fn89_op_c0 9 (by decide)]; rfl) rfl
      have h10 := runsTo_skip_inactive
        { ops := mv3FnOps_89, ip := 10, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive]) (by dsimp only; rw [mv3FnOps_89_size]; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [mv3Fn89_op_c0 10 (by decide)]; rfl | succ _ => omega)
      have h11 := runsTo_endif
        { ops := mv3FnOps_89, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip89 11 (by decide)) (by rw [mv3Fn89_op_c0 11 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2 (Int.ofNat.inj h))
      have ht : target = 4352 := by simp [target, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := mv3FnOps_89, ip := 7, codeSep := cs,
          stack := encodeBool false :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (ip89 7 (by decide)) (by rw [mv3Fn89_op_c0 7 (by decide)]; rfl) rfl
      have h8 := runsTo_skip_inactive
        { ops := mv3FnOps_89, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive]) (by dsimp only; rw [mv3FnOps_89_size]; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [mv3Fn89_op_c0 8 (by decide)]; rfl | succ _ => omega)
      have h9 := runsTo_else
        { ops := mv3FnOps_89, ip := 9, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip89 9 (by decide)) (by rw [mv3Fn89_op_c0 9 (by decide)]; rfl) rfl
      have h10 := step1_push
        { ops := mv3FnOps_89, ip := 10, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0x00, 0x11]) rfl hcfg hactT (ip89 10 (by decide)) (by rw [mv3Fn89_op_c0 10 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_4352] at h10
      have h11 := runsTo_endif
        { ops := mv3FnOps_89, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4352) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip89 11 (by decide)) (by rw [mv3Fn89_op_c0 11 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
  have htLe : target ≤ 4800 := by dsimp [target]; split <;> omega
  have hsibLe' : sibs.size ≤ target := hsibLe
  have hsubEq : Int.ofNat target - Int.ofNat sibs.data.size = Int.ofNat (target - sibs.size) := by
    change Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size)
    simp only [Int.ofNat_eq_natCast]; omega
  have hPost : RunsTo 7
      { ops := mv3FnOps_89, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_smallInt 3 hact (ip89 12 (by decide)) (by rw [mv3Fn89_op_c0 12 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 13 (by decide)) (by rw [mv3Fn89_op_c0 13 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (ip89 14 (by decide)) (by rw [mv3Fn89_op_c0 14 (by decide)]; rfl)
    apply rt_nip hact (ip89 15 (by decide)) (by rw [mv3Fn89_op_c0 15 (by decide)]; rfl)
    apply rt_sub hcfg hact (ip89 16 (by decide)) (by rw [mv3Fn89_op_c0 16 (by decide)]; rfl)
      (fitsNum_small target (by omega)) (fitsNum_small sibs.data.size (by change sibs.size < _; omega))
      (by rw [hsubEq]; exact fitsNum_small (target - sibs.size) (by omega))
    rw [hsubEq]
    have he0 : ByteArray.empty = encodeScriptNum 0 := rfl
    rw [he0]
    apply rt_num2bin hcfg hact (ip89 17 (by decide)) (by rw [mv3Fn89_op_c0 17 (by decide)]; rfl)
      (fitsNum_small (target - sibs.size) (by omega)) (by omega)
      (fitsNum_small 0 (by decide)) (padScriptNum_zero (target - sibs.size))
    apply rt_eqVerify hact (ip89 18 (by decide)) (by rw [mv3Fn89_op_c0 18 (by decide)]; rfl) hpad
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hBranch) hPost)

theorem mv3_fn89_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (sibs leaves : ByteArray) (inp0 : TxInput)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hidx : idx < 2 ^ 31)
    (hin0 : tx.inputs[0]? = some inp0)
    (hge0 : 7571 ≤ inp0.unlockingBytecode.size) (hle0 : inp0.unlockingBytecode.size ≤ 10000)
    (htag : inp0.unlockingBytecode.extract 7568 7569 = ByteArray.mk #[0x4d])
    (hszEq : decodeNatLE (inp0.unlockingBytecode.extract 7569 7571).data.toList =
             (inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size).size)
    (hshGe : 777 ≤ (inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size).size)
    (hqGe : 9 ≤ decodeNatLE ((inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size).extract 776 777).data.toList)
    (hqFit : 777 + 4 * decodeNatLE ((inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size).extract 776 777).data.toList ≤
             (inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size).size)
    (hmPos : 0 < (if idx = 2 then 9 else decodeNatLE ((inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size).extract 776 777).data.toList - 9)) :
    let shared := inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size
    let qCount := decodeNatLE (shared.extract 776 777).data.toList
    let qAll := shared.extract 777 (777 + 4 * qCount)
    let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
    RunsTo 56
      { ops := mv3FnOps_89, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 49, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let len2 := inp0.unlockingBytecode.extract 7569 7571
  let shared := inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size
  let qCountByte := shared.extract 776 777
  let qCount := decodeNatLE qCountByte.data.toList
  let qAll := shared.extract 777 (777 + 4 * qCount)
  let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
  have hshGe' : 777 ≤ shared.size := hshGe
  have hqGe' : 9 ≤ qCount := hqGe
  have hqFit' : 777 + 4 * qCount ≤ shared.size := hqFit
  have hmPos' : 0 < (if idx = 2 then 9 else qCount - 9) := hmPos
  have hlk17 := mv3FnLookup_of_hasTable htbl mv3FnLookup_17
  have hlk23 := mv3_t0_lk_small htbl 16 0x10 mv3FnBody_23 mv3_t0_enc_16 mv3FnLookup_23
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
      { ops := mv3FnOps_89, ip := 19, codeSep := cs,
        stack := [sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 36, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: qAll :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg hact (ip89 19 (by decide)) (by rw [mv3Fn89_op_c0 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn17_READ_HEAD_SHARED hact (ip89 20 (by decide)) (by rw [mv3Fn89_op_c0 20 (by decide)]; rfl) hlk17 decode_mv3FnBody_17
      ⟨hcfg, htbl, rfl, rfl, rfl, inp0, len2, shared, hin0, hle0, hge0, htag, rfl, rfl, hszEq, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x03]) hcfg hact (ip89 21 (by decide)) (by rw [mv3Fn89_op_c0 21 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_776]
    apply rt_split hcfg hact (ip89 22 (by decide)) (by rw [mv3Fn89_op_c0 22 (by decide)]; rfl) (fitsNum_small 776 (by decide)) (by omega)
    apply rt_nip hact (ip89 23 (by decide)) (by rw [mv3Fn89_op_c0 23 (by decide)]; rfl)
    apply rt_smallInt 1 hact (ip89 24 (by decide)) (by rw [mv3Fn89_op_c0 24 (by decide)]; rfl)
    apply rt_split hcfg hact (ip89 25 (by decide)) (by rw [mv3Fn89_op_c0 25 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by rw [hrem776Sz]; omega)
    rw [hqByteEq, hafterEq]
    apply rt_swap hact (ip89 26 (by decide)) (by rw [mv3Fn89_op_c0 26 (by decide)]; rfl)
    apply rt_smallInt 16 hact (ip89 27 (by decide)) (by rw [mv3Fn89_op_c0 27 (by decide)]; rfl)
    apply rt_invoke cert_mv3_fn23_UNP_U64_RAW hact (ip89 28 (by decide)) (by rw [mv3Fn89_op_c0 28 (by decide)]; rfl) hlk23 decode_mv3FnBody_23
      ⟨hcfg, rfl, rfl, rfl, qCountByte, shared.extract 777 shared.size :: shared :: sibs :: leaves :: [], by omega, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip89 29 (by decide)) (by rw [mv3Fn89_op_c0 29 (by decide)]; rfl)
    apply rt_lshift hcfg hact (ip89 30 (by decide)) (by rw [mv3Fn89_op_c0 30 (by decide)]; rfl)
      (fitsNum_small qCount (by omega)) (fitsNum_small 2 (by decide)) (by decide)
      (by rw [hshl]; exact fitsNum_small (4 * qCount) (by omega))
    rw [hshl]
    apply rt_split hcfg hact (ip89 31 (by decide)) (by rw [mv3Fn89_op_c0 31 (by decide)]; rfl)
      (fitsNum_small (4 * qCount) (by omega)) (by rw [hafterSz]; omega)
    rw [hqAllEq]
    apply rt_drop hact (ip89 32 (by decide)) (by rw [mv3Fn89_op_c0 32 (by decide)]; rfl)
    apply rt_inputIndex hact (ip89 33 (by decide)) (by rw [mv3Fn89_op_c0 33 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip89 34 (by decide)) (by rw [mv3Fn89_op_c0 34 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip89 35 (by decide)) (by rw [mv3Fn89_op_c0 35 (by decide)]; rfl)
      (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide))
    exact runsTo_refl _
  have hBranch : RunsTo 9
      { ops := mv3FnOps_89, ip := 36, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: qAll :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 45, codeSep := cs,
        stack := qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases h2 : idx = 2
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = true := by simp [h2]
      have hqs : qShard = qAll.extract 0 36 := by simp [qShard, h2]
      rw [hcond, hqs]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h36 := runsTo_if_enter
        { ops := mv3FnOps_89, ip := 36, codeSep := cs,
          stack := encodeBool true :: qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) (qAll :: shared :: sibs :: leaves :: [])
        rfl hact (ip89 36 (by decide)) (by rw [mv3Fn89_op_c0 36 (by decide)]; rfl) rfl
      have hThen : RunsTo 3
          { ops := mv3FnOps_89, ip := 37, codeSep := cs,
            stack := qAll :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_89, ip := 40, codeSep := cs,
            stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hactT (ip89 37 (by decide)) (by rw [mv3Fn89_op_c0 37 (by decide)]; rfl) (by decide) (by decide)
        rw [← enc_36]
        apply rt_split hcfg hactT (ip89 38 (by decide)) (by rw [mv3Fn89_op_c0 38 (by decide)]; rfl) (fitsNum_small 36 (by decide)) (by rw [hqAllSz]; omega)
        apply rt_drop hactT (ip89 39 (by decide)) (by rw [mv3Fn89_op_c0 39 (by decide)]; rfl)
        exact runsTo_refl _
      have h40 := runsTo_else
        { ops := mv3FnOps_89, ip := 40, codeSep := cs,
          stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip89 40 (by decide)) (by rw [mv3Fn89_op_c1 0 (by decide)]; rfl) rfl
      have hSkip := runsTo_skip_inactive
        { ops := mv3FnOps_89, ip := 41, codeSep := cs,
          stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 rfl (by simp [executionIsActive]) (by dsimp only; rw [mv3FnOps_89_size]; omega)
        (fun k hk => by
          have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hc with rfl | rfl | rfl <;> dsimp only
          · rw [mv3Fn89_op_c1 1 (by decide)]; rfl
          · rw [mv3Fn89_op_c1 2 (by decide)]; rfl
          · rw [mv3Fn89_op_c1 3 (by decide)]; rfl)
      have h44 := runsTo_endif
        { ops := mv3FnOps_89, ip := 44, codeSep := cs,
          stack := qAll.extract 0 36 :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip89 44 (by decide)) (by rw [mv3Fn89_op_c1 4 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h36 hThen) h40) hSkip) h44)
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2 (Int.ofNat.inj h))
      have hqs : qShard = qAll.extract 36 (4 * qCount) := by simp [qShard, h2]
      rw [hcond, hqs]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h36 := runsTo_if_enter
        { ops := mv3FnOps_89, ip := 36, codeSep := cs,
          stack := encodeBool false :: qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) (qAll :: shared :: sibs :: leaves :: [])
        rfl hact (ip89 36 (by decide)) (by rw [mv3Fn89_op_c0 36 (by decide)]; rfl) rfl
      have hSkip := runsTo_skip_inactive
        { ops := mv3FnOps_89, ip := 37, codeSep := cs,
          stack := qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 rfl (by simp [executionIsActive]) (by dsimp only; rw [mv3FnOps_89_size]; omega)
        (fun k hk => by
          have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hc with rfl | rfl | rfl <;> dsimp only
          · rw [mv3Fn89_op_c0 37 (by decide)]; rfl
          · rw [mv3Fn89_op_c0 38 (by decide)]; rfl
          · rw [mv3Fn89_op_c0 39 (by decide)]; rfl)
      have h40 := runsTo_else
        { ops := mv3FnOps_89, ip := 40, codeSep := cs,
          stack := qAll :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (ip89 40 (by decide)) (by rw [mv3Fn89_op_c1 0 (by decide)]; rfl) rfl
      have hElse : RunsTo 3
          { ops := mv3FnOps_89, ip := 41, codeSep := cs,
            stack := qAll :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_89, ip := 44, codeSep := cs,
            stack := qAll.extract 36 (4 * qCount) :: shared :: sibs :: leaves :: [],
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hactT (ip89 41 (by decide)) (by rw [mv3Fn89_op_c1 1 (by decide)]; rfl) (by decide) (by decide)
        rw [← enc_36]
        apply rt_split hcfg hactT (ip89 42 (by decide)) (by rw [mv3Fn89_op_c1 2 (by decide)]; rfl) (fitsNum_small 36 (by decide)) (by rw [hqAllSz]; omega)
        rw [hqAllSz]
        apply rt_nip hactT (ip89 43 (by decide)) (by rw [mv3Fn89_op_c1 3 (by decide)]; rfl)
        exact runsTo_refl _
      have h44 := runsTo_endif
        { ops := mv3FnOps_89, ip := 44, codeSep := cs,
          stack := qAll.extract 36 (4 * qCount) :: shared :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (ip89 44 (by decide)) (by rw [mv3Fn89_op_c1 4 (by decide)]; rfl) rfl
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
      { ops := mv3FnOps_89, ip := 45, codeSep := cs,
        stack := qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 49, codeSep := cs,
        stack := qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_size hact (ip89 45 (by decide)) (by rw [mv3Fn89_op_c1 5 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip89 46 (by decide)) (by rw [mv3Fn89_op_c1 6 (by decide)]; rfl) (by decide) (by decide)
    change RunsTo _ { ops := mv3FnOps_89, ip := 47, codeSep := cs,
                      stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat qShard.data.size) :: qShard :: shared :: sibs :: leaves :: [],
                      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    apply rt_gt hcfg hact (ip89 47 (by decide)) (by rw [mv3Fn89_op_c1 7 (by decide)]; rfl)
      (fitsNum_small qShard.data.size (by omega)) (fitsNum_small 0 (by decide))
    apply rt_verify hact (ip89 48 (by decide)) (by rw [mv3Fn89_op_c1 8 (by decide)]; rfl)
      (by have hgt : decide (Int.ofNat qShard.data.size > Int.ofNat 0) = true := decide_eq_true hqsPos
          rw [hgt]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hBranch) hPost)

/-! ## Section 4: Phase 3 (Loop 1 Leaf SHA-256 Hashing + `MERKLE_PRUNED` `fn 99`) -/

theorem mv3_fn89_loop1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest alt : List ByteArray)
    (qShard leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hqSz : qShard.size = 4 * m) (hlSz : leaves.size = 528 * m) :
    ∀ (k off : Nat) (acc : ByteArray),
      1 ≤ k → off + k = m → acc.size + 36 * k ≤ 10000 →
      RunsTo (15 * k)
        { ops := mv3FnOps_89, ip := 55, codeSep := cs,
          stack := qShard.extract (4 * off) (4 * m) :: leaves.extract (528 * off) (528 * m) :: acc :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 70, codeSep := cs,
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
        { ops := mv3FnOps_89, ip := 55, codeSep := cs,
          stack := qRem :: lRem :: acc :: rest, altStack := alt,
          controlStack := .loop 54 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 69, codeSep := cs,
          stack := encodeBool ((4 * k') == 0) :: qTail :: lTail :: (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))) (by decide)
      apply rt_smallInt 4 hact1 (ip89 55 (by decide)) (by rw [mv3Fn89_op_c1 15 (by decide)]; rfl)
      apply rt_split hcfg hact1 (ip89 56 (by decide)) (by rw [mv3Fn89_op_c1 16 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by rw [hqRemSz]; omega)
      rw [hq0, hq1]
      apply rt_toAlt hact1 (ip89 57 (by decide)) (by rw [mv3Fn89_op_c1 17 (by decide)]; rfl)
      apply rt_swap hact1 (ip89 58 (by decide)) (by rw [mv3Fn89_op_c1 18 (by decide)]; rfl)
      apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact1 (ip89 59 (by decide)) (by rw [mv3Fn89_op_c1 19 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_528]
      apply rt_split hcfg hact1 (ip89 60 (by decide)) (by rw [mv3Fn89_op_c1 20 (by decide)]; rfl) (fitsNum_small 528 (by decide)) (by rw [hlRemSz]; omega)
      rw [hl0, hl1]
      apply rt_toAlt hact1 (ip89 61 (by decide)) (by rw [mv3Fn89_op_c1 21 (by decide)]; rfl)
      apply rt_sha256 hact1 (ip89 62 (by decide)) (by rw [mv3Fn89_op_c1 22 (by decide)]; rfl)
      apply rt_cat hcfg hact1 (ip89 63 (by decide)) (by rw [mv3Fn89_op_c1 23 (by decide)]; rfl) (by change (qIdx4 ++ Sha256.sha256 lRaw).size ≤ 10000; omega)
      apply rt_cat hcfg hact1 (ip89 64 (by decide)) (by rw [mv3Fn89_op_c1 24 (by decide)]; rfl) (by change (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)).size ≤ 10000; omega)
      apply rt_fromAlt hact1 (ip89 65 (by decide)) (by rw [mv3Fn89_op_c1 25 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip89 66 (by decide)) (by rw [mv3Fn89_op_c1 26 (by decide)]; rfl)
      apply rt_size hact1 (ip89 67 (by decide)) (by rw [mv3Fn89_op_c1 27 (by decide)]; rfl)
      rw [hqTailSz]
      apply rt_not hcfg hact1 (ip89 68 (by decide)) (by rw [mv3Fn89_op_c1 28 (by decide)]; rfl) (fitsNum_small (4 * k') (by omega))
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
        { ops := mv3FnOps_89, ip := 69, codeSep := cs,
          stack := encodeBool true :: qTail :: lTail :: (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        54 ctrl (encodeBool true) _ rfl hact (ip89 69 (by decide)) (by rw [mv3Fn89_op_c1 29 (by decide)]; rfl) rfl rfl rfl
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
        { ops := mv3FnOps_89, ip := 69, codeSep := cs,
          stack := encodeBool false :: qTail :: lTail :: (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) :: rest,
          altStack := alt, controlStack := .loop 54 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        54 ctrl (encodeBool false) _ rfl hact (ip89 69 (by decide)) (by rw [mv3Fn89_op_c1 29 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (off + 1) (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) (by omega) (by omega) (by rw [hacc'Sz]; omega)
      have hEnc : acc ++ encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves off (k'' + 2)) =
          (acc ++ (qIdx4 ++ Sha256.sha256 lRaw)) ++ encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves (off + 1) (k'' + 1)) := by
        simp only [roleT0MerkleLeaves, encodeMerkleLeaves, hEntryEq, ba_append_assoc', lRaw]
      rw [hEnc]
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

theorem mv3_fn89_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (qShard shared sibs leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hmPos : 0 < m) (hmLt : m < 256)
    (hqSz : qShard.size = 4 * m) (hlSz : leaves.size = 528 * m) (hshGe : 32 ≤ shared.size)
    (hmerkle : merklePrunedSpec (shared.extract 0 32) 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs) :
    RunsTo (22 + 15 * m + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs)
      { ops := mv3FnOps_89, ip := 49, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk49 := mv3FnLookup_of_hasTable htbl mv3FnLookup_49
  have hPre : RunsTo 6
      { ops := mv3FnOps_89, ip := 49, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 55, codeSep := cs,
        stack := qShard :: leaves :: ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := .loop 54 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 1))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip89 49 (by decide)) (by rw [mv3Fn89_op_c1 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 4 hact (ip89 50 (by decide)) (by rw [mv3Fn89_op_c1 10 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 51 (by decide)) (by rw [mv3Fn89_op_c1 11 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 2 hact (ip89 52 (by decide)) (by rw [mv3Fn89_op_c1 12 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 53 (by decide)) (by rw [mv3Fn89_op_c1 13 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    exact runsTo_begin _ rfl hact (ip89 54 (by decide)) (by rw [mv3Fn89_op_c1 14 (by decide)]; rfl)
  have hLoop := mv3_fn89_loop1 tx idx cfg fn cs ctrl [qShard, shared, sibs, leaves] alt qShard leaves m hcfg hact hqSz hlSz
    m 0 ByteArray.empty hmPos (by omega) (by change 0 + 36 * m ≤ 10000; omega)
  have hqFull : qShard.extract (4 * 0) (4 * m) = qShard := by rw [Nat.mul_zero, ← hqSz]; exact ba_extract_full qShard
  have hlFull : leaves.extract (528 * 0) (528 * m) = leaves := by rw [Nat.mul_zero, ← hlSz]; exact ba_extract_full leaves
  rw [hqFull, hlFull, ba_append_empty_left'] at hLoop
  let layerBlob := encodeMerkleLeaves (roleT0MerkleLeaves qShard leaves 0 m)
  have hPost : RunsTo (16 + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs)
      { ops := mv3FnOps_89, ip := 70, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty :: layerBlob :: qShard :: shared :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs + 0)))))))))))))))) (by omega)
    apply rt_drop hact (ip89 70 (by decide)) (by rw [mv3Fn89_op_c1 30 (by decide)]; rfl)
    apply rt_size hact (ip89 71 (by decide)) (by rw [mv3Fn89_op_c1 31 (by decide)]; rfl)
    apply rt_nip hact (ip89 72 (by decide)) (by rw [mv3Fn89_op_c1 32 (by decide)]; rfl)
    apply rt_not hcfg hact (ip89 73 (by decide)) (by rw [mv3Fn89_op_c1 33 (by decide)]; rfl) (fitsNum_small 0 (by decide))
    apply rt_verify hact (ip89 74 (by decide)) (by rw [mv3Fn89_op_c1 34 (by decide)]; rfl)
      (by rw [encodeNotInt_nat 0]; rfl)
    apply rt_smallInt 2 hact (ip89 75 (by decide)) (by rw [mv3Fn89_op_c1 35 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 76 (by decide)) (by rw [mv3Fn89_op_c1 36 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip89 77 (by decide)) (by rw [mv3Fn89_op_c1 37 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_32]
    apply rt_split hcfg hact (ip89 78 (by decide)) (by rw [mv3Fn89_op_c1 38 (by decide)]; rfl) (fitsNum_small 32 (by decide)) hshGe
    apply rt_drop hact (ip89 79 (by decide)) (by rw [mv3Fn89_op_c1 39 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip89 80 (by decide)) (by rw [mv3Fn89_op_c2 0 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_19]
    apply rt_rot hact (ip89 81 (by decide)) (by rw [mv3Fn89_op_c2 1 (by decide)]; rfl)
    apply rt_smallInt 5 hact (ip89 82 (by decide)) (by rw [mv3Fn89_op_c2 2 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 83 (by decide)) (by rw [mv3Fn89_op_c2 3 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x4d]) hcfg hact (ip89 84 (by decide)) (by rw [mv3Fn89_op_c2 4 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn49_MERKLE_PRUNED hact (ip89 85 (by decide)) (by rw [mv3Fn89_op_c2 5 (by decide)]; rfl) hlk49 decode_mv3FnBody_49
      ⟨hcfg, rfl, rfl, shared.extract 0 32, 19, roleT0MerkleLeaves qShard leaves 0 m, sibs, [qShard, shared, sibs, leaves],
       hmerkle, rfl, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 5: Phase 4 (Stash `alphas0`, `MK_POW` `fn 97`, Loop 2 `POW5` `fn 98`) -/

/-- Query pair list `[(leaf512_off, ybi_off), ..., (leaf512_{off+k-1}, ybi_{off+k-1})]`. -/
def mv3RoleT0Pairs (qShard leaves : ByteArray) : Nat → Nat → List (ByteArray × Int)
  | _, 0 => []
  | off, k + 1 =>
    (leaves.extract (528 * off) (528 * off + 512), (W25_INV ^ readU32LE qShard (4 * off)) % P) ::
    mv3RoleT0Pairs qShard leaves (off + 1) k

theorem mv3RoleT0Pairs_snoc (qShard leaves : ByteArray) (off k : Nat) :
    mv3RoleT0Pairs qShard leaves off (k + 1) =
      mv3RoleT0Pairs qShard leaves off k ++
      [(leaves.extract (528 * (off + k)) (528 * (off + k) + 512),
        (W25_INV ^ readU32LE qShard (4 * (off + k))) % P)] := by
  induction k generalizing off with
  | zero => simp [mv3RoleT0Pairs]
  | succ k' ih =>
    simp only [mv3RoleT0Pairs, List.cons_append]
    congr 1
    have h := ih (off + 1)
    rw [show off + 1 + k' = off + (k' + 1) by omega] at h
    exact h

theorem roleT0MerkleLeaves_mem (qShard leaves : ByteArray) :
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

theorem mv3_fn89_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest : List ByteArray)
    (qShard leaves : ByteArray) (t4 t3 t2 t1 t0 : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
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
        { ops := mv3FnOps_89, ip := 104, codeSep := cs,
          stack := qShard.extract (4 * off) (4 * m) :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := altAcc, controlStack := .loop 103 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 117, codeSep := cs,
          stack := ByteArray.empty :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := ((mv3RoleT0Pairs qShard leaves off k).map (fun p => encodeScriptNum p.2)).reverse ++ altAcc,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 103 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk23 := mv3_t0_lk_small htbl 16 0x10 mv3FnBody_23 mv3_t0_enc_16 mv3FnLookup_23
  have hlk45 := mv3FnLookup_of_hasTable htbl mv3FnLookup_45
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
        { ops := mv3FnOps_89, ip := 104, codeSep := cs,
          stack := qRem :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := altAcc, controlStack := .loop 103 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 116, codeSep := cs,
          stack := encodeBool ((4 * k') == 0) :: qTail :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := encodeScriptNum ((W25_INV ^ e) % P) :: altAcc,
          controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + 98 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
      apply rt_smallInt 4 hact1 (ip89 104 (by decide)) (by rw [mv3Fn89_op_c2 24 (by decide)]; rfl)
      apply rt_split hcfg hact1 (ip89 105 (by decide)) (by rw [mv3Fn89_op_c2 25 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by rw [hqRemSz]; omega)
      rw [hq0, hq1]
      apply rt_toAlt hact1 (ip89 106 (by decide)) (by rw [mv3Fn89_op_c2 26 (by decide)]; rfl)
      apply rt_smallInt 16 hact1 (ip89 107 (by decide)) (by rw [mv3Fn89_op_c2 27 (by decide)]; rfl)
      apply rt_invoke cert_mv3_fn23_UNP_U64_RAW hact1 (ip89 108 (by decide)) (by rw [mv3Fn89_op_c2 28 (by decide)]; rfl) hlk23 decode_mv3FnBody_23
        ⟨hcfg, rfl, rfl, rfl, qIdx4, t4 :: t3 :: t2 :: t1 :: t0 :: rest, by omega, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x4c]) hcfg hact1 (ip89 109 (by decide)) (by rw [mv3Fn89_op_c2 29 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn45_POW5 hact1 (ip89 110 (by decide)) (by rw [mv3Fn89_op_c2 30 (by decide)]; rfl) hlk45 decode_mv3FnBody_45
        ⟨hcfg, rfl, rfl, rfl, e, t4, t3, t2, t1, t0,
         (fun k => (W25_INV ^ (k * 2 ^ 16)) % P), (fun k => (W25_INV ^ (k * 2 ^ 12)) % P),
         (fun k => (W25_INV ^ (k * 2 ^ 8)) % P), (fun k => (W25_INV ^ (k * 2 ^ 4)) % P),
         (fun k => (W25_INV ^ k) % P), rest,
         heLt, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
      rw [hpowEq]
      apply rt_fromAlt hact1 (ip89 111 (by decide)) (by rw [mv3Fn89_op_c2 31 (by decide)]; rfl)
      apply rt_swap hact1 (ip89 112 (by decide)) (by rw [mv3Fn89_op_c2 32 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip89 113 (by decide)) (by rw [mv3Fn89_op_c2 33 (by decide)]; rfl)
      apply rt_size hact1 (ip89 114 (by decide)) (by rw [mv3Fn89_op_c2 34 (by decide)]; rfl)
      rw [hqTailSz]
      apply rt_not hcfg hact1 (ip89 115 (by decide)) (by rw [mv3Fn89_op_c2 35 (by decide)]; rfl) (fitsNum_small (4 * k') (by omega))
      rw [encodeNotInt_nat (4 * k')]
      exact runsTo_refl _
    cases k' with
    | zero =>
      have hqtEmpty : qTail = ByteArray.empty := by
        apply ba_ext; apply Array.toList_inj.mp
        exact List.eq_nil_of_length_eq_zero hqTailSz
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_89, ip := 116, codeSep := cs,
          stack := encodeBool true :: qTail :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := encodeScriptNum ((W25_INV ^ e) % P) :: altAcc,
          controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        103 ctrl (encodeBool true) _ rfl hact (ip89 116 (by decide)) (by rw [mv3Fn89_op_c2 36 (by decide)]; rfl) rfl rfl rfl
      have hbt : ((4 * 0) == 0) = true := rfl
      rw [hbt, hqtEmpty, heEq] at hBody
      rw [hqtEmpty, heEq] at hExit
      have hAlt1 : ((mv3RoleT0Pairs qShard leaves off 1).map (fun p => encodeScriptNum p.2)).reverse ++ altAcc =
          encodeScriptNum ((W25_INV ^ readU32LE qShard (4 * off)) % P) :: altAcc := by
        simp [mv3RoleT0Pairs]
      rw [hAlt1]
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ k'' =>
      have hbf : ((4 * (k'' + 1)) == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_89, ip := 116, codeSep := cs,
          stack := encodeBool false :: qTail :: t4 :: t3 :: t2 :: t1 :: t0 :: rest,
          altStack := encodeScriptNum ((W25_INV ^ e) % P) :: altAcc,
          controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        103 ctrl (encodeBool false) _ rfl hact (ip89 116 (by decide)) (by rw [mv3Fn89_op_c2 36 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (off + 1) (encodeScriptNum ((W25_INV ^ e) % P) :: altAcc) (by omega) (by omega)
      have hAltEq : ((mv3RoleT0Pairs qShard leaves (off + 1) (k'' + 1)).map (fun p => encodeScriptNum p.2)).reverse ++
          (encodeScriptNum ((W25_INV ^ e) % P) :: altAcc) =
          ((mv3RoleT0Pairs qShard leaves off (k'' + 2)).map (fun p => encodeScriptNum p.2)).reverse ++ altAcc := by
        simp only [mv3RoleT0Pairs, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, heEq]
      rw [hAltEq] at hRec
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

theorem mv3_fn89_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (qShard shared sibs leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hmPos : 0 < m) (hmLt : m < 256) (hqSz : qShard.size = 4 * m) (hshGe : 176 ≤ shared.size)
    (hqLt : ∀ i : Nat, i < m → readU32LE qShard (4 * i) < 2 ^ 20) :
    RunsTo (1402 + 114 * m)
      { ops := mv3FnOps_89, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((mv3RoleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk44 := mv3FnLookup_of_hasTable htbl mv3FnLookup_44
  have hw25C : FpCanon W25_INV := by unfold FpCanon W25_INV P; decide
  rcases mkPowTablesSpec_5_isPowTable16 W25_INV hw25C with ⟨t4, t3, t2, t1, t0, hmkEq, ht4, ht3, ht2, ht1, ht0⟩
  have hrem32Sz : (shared.extract 32 shared.size).size = shared.size - 32 := by
    rw [ba_size_extract shared 32 shared.size (by omega)]; omega
  have halphasEq : (shared.extract 32 shared.size).extract 0 144 = shared.extract 32 176 :=
    ba_extract_extract shared 32 shared.size 0 144 (by omega) (by omega)
  have hPre : RunsTo 1398
      { ops := mv3FnOps_89, ip := 86, codeSep := cs,
        stack := [qShard, shared, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 104, codeSep := cs,
        stack := qShard :: t4 :: t3 :: t2 :: t1 :: t0 :: qShard :: shared :: sibs :: leaves :: [],
        altStack := ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := .loop 103 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (5 + 275 * 5) + (1 + (1 + 1))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (ip89 86 (by decide)) (by rw [mv3Fn89_op_c2 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 87 (by decide)) (by rw [mv3Fn89_op_c2 7 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip89 88 (by decide)) (by rw [mv3Fn89_op_c2 8 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_32]
    apply rt_split hcfg hact (ip89 89 (by decide)) (by rw [mv3Fn89_op_c2 9 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by omega)
    apply rt_nip hact (ip89 90 (by decide)) (by rw [mv3Fn89_op_c2 10 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (ip89 91 (by decide)) (by rw [mv3Fn89_op_c2 11 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_144]
    apply rt_split hcfg hact (ip89 92 (by decide)) (by rw [mv3Fn89_op_c2 12 (by decide)]; rfl) (fitsNum_small 144 (by decide)) (by rw [hrem32Sz]; omega)
    rw [halphasEq]
    apply rt_drop hact (ip89 93 (by decide)) (by rw [mv3Fn89_op_c2 13 (by decide)]; rfl)
    apply rt_toAlt hact (ip89 94 (by decide)) (by rw [mv3Fn89_op_c2 14 (by decide)]; rfl)
    apply rt_op1Negate hact (ip89 95 (by decide)) (by rw [mv3Fn89_op_c2 15 (by decide)]; rfl)
    apply rt_toAlt hact (ip89 96 (by decide)) (by rw [mv3Fn89_op_c2 16 (by decide)]; rfl)
    apply rt_push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00])
      hcfg hact (ip89 97 (by decide)) (by rw [mv3Fn89_op_c2 17 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_w25Inv]
    apply rt_smallInt 5 hact (ip89 98 (by decide)) (by rw [mv3Fn89_op_c2 18 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x4b]) hcfg hact (ip89 99 (by decide)) (by rw [mv3Fn89_op_c2 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn44_MK_POW hact (ip89 100 (by decide)) (by rw [mv3Fn89_op_c2 20 (by decide)]; rfl) hlk44 decode_mv3FnBody_44
      ⟨hcfg, htbl, rfl, rfl, 5, W25_INV, [qShard, shared, sibs, leaves], by decide, by decide, hw25C, rfl, rfl, rfl⟩
    rw [hmkEq]
    dsimp only [List.cons_append, List.nil_append]
    apply rt_smallInt 5 hact (ip89 101 (by decide)) (by rw [mv3Fn89_op_c2 21 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 102 (by decide)) (by rw [mv3Fn89_op_c2 22 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    exact runsTo_begin _ rfl hact (ip89 103 (by decide)) (by rw [mv3Fn89_op_c2 23 (by decide)]; rfl)
  have hLoop := mv3_fn89_loop2 tx idx cfg fn cs ctrl [qShard, shared, sibs, leaves]
    qShard leaves t4 t3 t2 t1 t0 m hcfg htbl hact hmLt hqSz hqLt ht4 ht3 ht2 ht1 ht0
    m 0 (ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt) hmPos (by omega)
  have hqFull : qShard.extract (4 * 0) (4 * m) = qShard := by rw [Nat.mul_zero, ← hqSz]; exact ba_extract_full qShard
  rw [hqFull] at hLoop
  have hPost : RunsTo 4
      { ops := mv3FnOps_89, ip := 117, codeSep := cs,
        stack := ByteArray.empty :: t4 :: t3 :: t2 :: t1 :: t0 :: qShard :: shared :: sibs :: leaves :: [],
        altStack := ((mv3RoleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((mv3RoleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_drop hact (ip89 117 (by decide)) (by rw [mv3Fn89_op_c2 37 (by decide)]; rfl)
    apply rt_2drop hact (ip89 118 (by decide)) (by rw [mv3Fn89_op_c2 38 (by decide)]; rfl)
    apply rt_2drop hact (ip89 119 (by decide)) (by rw [mv3Fn89_op_c2 39 (by decide)]; rfl)
    apply rt_drop hact (ip89 120 (by decide)) (by rw [mv3Fn89_op_c3 0 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 6: Phase 5 (Loop 3 Pairing `(leaf512_i, ybi_i)`) -/

/-- Stack encoding of `(leaf512, ybi)` pairs: `ybi_0 :: leaf512_0 :: ... :: ybi_{k-1} :: leaf512_{k-1}`. -/
def mv3EncodePairsStk : List (ByteArray × Int) → List ByteArray
  | [] => []
  | (leaf, ybi) :: rest => encodeScriptNum ybi :: leaf :: mv3EncodePairsStk rest

theorem mv3EncodePairsStk_append (a b : List (ByteArray × Int)) :
    mv3EncodePairsStk (a ++ b) = mv3EncodePairsStk a ++ mv3EncodePairsStk b := by
  induction a with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨leaf, ybi⟩
    simp only [List.cons_append, mv3EncodePairsStk, ih]

theorem mv3_fn89_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (altRest : List ByteArray)
    (qShard leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hmLt : m < 256) (hlSz : leaves.size = 528 * m) :
    ∀ (k : Nat) (stkAcc : List ByteArray),
      1 ≤ k → k ≤ m →
      RunsTo (12 * k)
        { ops := mv3FnOps_89, ip := 125, codeSep := cs,
          stack := leaves.extract 0 (528 * k) :: stkAcc,
          altStack := ((mv3RoleT0Pairs qShard leaves 0 k).map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 137, codeSep := cs,
          stack := ByteArray.empty :: (mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 k) ++ stkAcc),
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
    have hAltSplit : ((mv3RoleT0Pairs qShard leaves 0 (k' + 1)).map (fun p => encodeScriptNum p.2)).reverse ++ altRest =
        encodeScriptNum ybi :: (((mv3RoleT0Pairs qShard leaves 0 k').map (fun p => encodeScriptNum p.2)).reverse ++ altRest) := by
      rw [mv3RoleT0Pairs_snoc]
      simp only [Nat.zero_add, List.map_append, List.map_cons, List.map_nil,
                 List.reverse_append, List.reverse_cons, List.reverse_nil,
                 List.nil_append, List.singleton_append, List.cons_append, ybi]
    rw [hAltSplit]
    have hBody : RunsTo 11
        { ops := mv3FnOps_89, ip := 125, codeSep := cs,
          stack := lPref :: stkAcc,
          altStack := encodeScriptNum ybi :: (((mv3RoleT0Pairs qShard leaves 0 k').map (fun p => encodeScriptNum p.2)).reverse ++ altRest),
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 136, codeSep := cs,
          stack := encodeBool ((528 * k') == 0) :: lInit :: encodeScriptNum ybi :: leaf512 :: stkAcc,
          altStack := ((mv3RoleT0Pairs qShard leaves 0 k').map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
      apply rt_size hact1 (ip89 125 (by decide)) (by rw [mv3Fn89_op_c3 5 (by decide)]; rfl)
      rw [hlPrefSz]
      apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact1 (ip89 126 (by decide)) (by rw [mv3Fn89_op_c3 6 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_528]
      apply rt_sub hcfg hact1 (ip89 127 (by decide)) (by rw [mv3Fn89_op_c3 7 (by decide)]; rfl)
        (fitsNum_small (528 * (k' + 1)) (by omega)) (fitsNum_small 528 (by decide))
        (by rw [hsubEq]; exact fitsNum_small (528 * k') (by omega))
      rw [hsubEq]
      apply rt_split hcfg hact1 (ip89 128 (by decide)) (by rw [mv3Fn89_op_c3 8 (by decide)]; rfl)
        (fitsNum_small (528 * k') (by omega)) (by change 528 * k' ≤ lPref.data.size; rw [hlPrefSz]; omega)
      rw [hsp0, hsp1]
      apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x02]) hcfg hact1 (ip89 129 (by decide)) (by rw [mv3Fn89_op_c3 9 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_512]
      apply rt_split hcfg hact1 (ip89 130 (by decide)) (by rw [mv3Fn89_op_c3 10 (by decide)]; rfl)
        (fitsNum_small 512 (by decide)) (by rw [hlLastSz]; decide)
      rw [hl512Eq]
      apply rt_drop hact1 (ip89 131 (by decide)) (by rw [mv3Fn89_op_c3 11 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip89 132 (by decide)) (by rw [mv3Fn89_op_c3 12 (by decide)]; rfl)
      apply rt_rot hact1 (ip89 133 (by decide)) (by rw [mv3Fn89_op_c3 13 (by decide)]; rfl)
      apply rt_size hact1 (ip89 134 (by decide)) (by rw [mv3Fn89_op_c3 14 (by decide)]; rfl)
      rw [hlInitSz]
      apply rt_not hcfg hact1 (ip89 135 (by decide)) (by rw [mv3Fn89_op_c3 15 (by decide)]; rfl) (fitsNum_small (528 * k') (by omega))
      rw [encodeNotInt_nat (528 * k')]
      exact runsTo_refl _
    cases k' with
    | zero =>
      have hlInitEmpty : lInit = ByteArray.empty := by
        apply ba_ext; apply Array.toList_inj.mp
        exact List.eq_nil_of_length_eq_zero hlInitSz
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_89, ip := 136, codeSep := cs,
          stack := encodeBool true :: lInit :: encodeScriptNum ybi :: leaf512 :: stkAcc,
          altStack := ((mv3RoleT0Pairs qShard leaves 0 0).map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        124 ctrl (encodeBool true) _ rfl hact (ip89 136 (by decide)) (by rw [mv3Fn89_op_c3 16 (by decide)]; rfl) rfl rfl rfl
      have hbt : ((528 * 0) == 0) = true := rfl
      rw [hbt, hlInitEmpty] at hBody
      rw [hlInitEmpty] at hExit
      have hStk1 : mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 1) ++ stkAcc =
          encodeScriptNum ybi :: leaf512 :: stkAcc := by
        simp [mv3RoleT0Pairs, mv3EncodePairsStk, leaf512, ybi]
      rw [hStk1]
      exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
    | succ k'' =>
      have hbf : ((528 * (k'' + 1)) == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_89, ip := 136, codeSep := cs,
          stack := encodeBool false :: lInit :: encodeScriptNum ybi :: leaf512 :: stkAcc,
          altStack := ((mv3RoleT0Pairs qShard leaves 0 (k'' + 1)).map (fun p => encodeScriptNum p.2)).reverse ++ altRest,
          controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        124 ctrl (encodeBool false) _ rfl hact (ip89 136 (by decide)) (by rw [mv3Fn89_op_c3 16 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (encodeScriptNum ybi :: leaf512 :: stkAcc) (by omega) (by omega)
      have hStkEq : mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 (k'' + 1)) ++ (encodeScriptNum ybi :: leaf512 :: stkAcc) =
          mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 (k'' + 2)) ++ stkAcc := by
        conv => rhs; rw [mv3RoleT0Pairs_snoc, mv3EncodePairsStk_append]
        simp only [Nat.zero_add, mv3EncodePairsStk, List.append_assoc, List.cons_append, List.nil_append, leaf512, ybi]
      rw [hStkEq] at hRec
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

theorem mv3_fn89_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (qShard shared sibs leaves : ByteArray) (m : Nat)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hmPos : 0 < m) (hmLt : m < 256) (hlSz : leaves.size = 528 * m) :
    RunsTo (7 + 12 * m)
      { ops := mv3FnOps_89, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((mv3RoleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 140, codeSep := cs,
        stack := mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 m) ++
                 ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 4
      { ops := mv3FnOps_89, ip := 121, codeSep := cs,
        stack := [qShard, shared, sibs, leaves],
        altStack := ((mv3RoleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 125, codeSep := cs,
        stack := leaves :: ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := ((mv3RoleT0Pairs qShard leaves 0 m).map (fun p => encodeScriptNum p.2)).reverse ++
                    ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := .loop 124 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 1))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip89 121 (by decide)) (by rw [mv3Fn89_op_c3 1 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 4 hact (ip89 122 (by decide)) (by rw [mv3Fn89_op_c3 2 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 123 (by decide)) (by rw [mv3Fn89_op_c3 3 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    exact runsTo_begin _ rfl hact (ip89 124 (by decide)) (by rw [mv3Fn89_op_c3 4 (by decide)]; rfl)
  have hLoop := mv3_fn89_loop3 tx idx cfg fn cs ctrl (ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt)
    qShard leaves m hcfg hact hmLt hlSz m (ByteArray.empty :: qShard :: shared :: sibs :: leaves :: []) hmPos (Nat.le_refl m)
  have hlFull : leaves.extract 0 (528 * m) = leaves := by rw [← hlSz]; exact ba_extract_full leaves
  rw [hlFull] at hLoop
  have hPost : RunsTo 3
      { ops := mv3FnOps_89, ip := 137, codeSep := cs,
        stack := ByteArray.empty :: (mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 m) ++
                 ByteArray.empty :: qShard :: shared :: sibs :: leaves :: []),
        altStack := ByteArray.mk #[0x81] :: shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 140, codeSep := cs,
        stack := mv3EncodePairsStk (mv3RoleT0Pairs qShard leaves 0 m) ++
                 ByteArray.empty :: qShard :: shared :: sibs :: leaves :: [],
        altStack := shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_drop hact (ip89 137 (by decide)) (by rw [mv3Fn89_op_c3 17 (by decide)]; rfl)
    apply rt_fromAlt hact (ip89 138 (by decide)) (by rw [mv3Fn89_op_c3 18 (by decide)]; rfl)
    apply rt_drop hact (ip89 139 (by decide)) (by rw [mv3Fn89_op_c3 19 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

end CashVM.MiniVmV3Cert
