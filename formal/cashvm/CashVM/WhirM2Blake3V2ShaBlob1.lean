import CashVM.WhirM2Blake3V2ShaBlob1A
namespace CashVM.WhirM2Blake3V2Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_18 : m2v2B1BlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_18 = m2v2B1ShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_19 : m2v2B1BlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_19 = m2v2B1ShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_20 : m2v2B1BlkBatch_80.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_20 = m2v2B1ShaSt_21 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_21 : m2v2B1BlkBatch_84.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_21 = m2v2B1ShaSt_22 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_22 : m2v2B1BlkBatch_88.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_22 = m2v2B1ShaSt_23 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_23 : m2v2B1BlkBatch_92.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_23 = m2v2B1ShaSt_24 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_24 : m2v2B1BlkBatch_96.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_24 = m2v2B1ShaSt_25 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_25 : m2v2B1BlkBatch_100.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_25 = m2v2B1ShaSt_26 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_26 : m2v2B1BlkBatch_104.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_26 = m2v2B1ShaSt_27 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_27 : m2v2B1BlkBatch_108.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_27 = m2v2B1ShaSt_28 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_28 : m2v2B1BlkBatch_112.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_28 = m2v2B1ShaSt_29 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_29 : m2v2B1BlkBatch_116.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_29 = m2v2B1ShaSt_30 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_30 : m2v2B1BlkBatch_120.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_30 = m2v2B1ShaSt_31 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_31 : m2v2B1BlkBatch_124.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_31 = m2v2B1ShaSt_32 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_32 : m2v2B1BlkBatch_128.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_32 = m2v2B1ShaSt_33 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_33 : m2v2B1BlkBatch_132.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_33 = m2v2B1ShaSt_34 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_34 : m2v2B1BlkBatch_136.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_34 = m2v2B1ShaSt_35 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_35 : [m2v2B1PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_35 = m2v2B1ShaSt_36 := by decide
private theorem m2v2B1_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 8) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 47 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 8).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 8 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 9 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (8 + 1) = 9 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : (9 : Nat) ≤ 56 := by decide
  simp only [hle, ↓reduceIte, show (56 : Nat) - 9 = 47 by decide, Array.append_assoc]
private def m2v2B1ShaChunks : List (Array UInt8) := m2v2B1First139 ++ [m2v2B1PadBlk]
set_option maxRecDepth 40000 in
private theorem m2v2B1ShaChunks_len : ∀ c ∈ m2v2B1ShaChunks, c.size = 64 := by
  have hall : m2v2B1ShaChunks.all (fun c => c.size == 64) = true := by
    unfold m2v2B1ShaChunks m2v2B1First139; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 40000 in
private theorem m2v2B1First139_size : (flattenChunks m2v2B1First139).size = 8896 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 40000 in
private theorem m2v2B1Pad_eq : (m2v2B1Last8.push 0x80) ++ (List.replicate 47 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((8896 + 8).toUInt64 * 8)).toArray = m2v2B1PadBlk := by decide
private theorem m2v2B1ShaChunks_flat : flattenChunks m2v2B1ShaChunks = Sha256.padBytes whirM2V2_blob1.data := by
  change flattenChunks (m2v2B1First139 ++ [m2v2B1PadBlk]) = Sha256.padBytes (flattenChunks (m2v2B1First139 ++ [m2v2B1Last8]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks m2v2B1First139).size % 64 = 0 := by rw [m2v2B1First139_size]
  have hlast : m2v2B1Last8.size = 8 := by decide
  rw [m2v2B1_padBytes_append_last (flattenChunks m2v2B1First139) m2v2B1Last8 hpre hlast, m2v2B1First139_size, m2v2B1Pad_eq]
theorem whirM2V2_sha256_blob1 : Sha256.sha256 whirM2V2_blob1 = whirM2V2_blob1Hash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks whirM2V2_blob1.data m2v2B1ShaChunks m2v2B1ShaChunks_len m2v2B1ShaChunks_flat]
  have hfold : m2v2B1ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = m2v2B1ShaSt_36 := by
    unfold m2v2B1ShaChunks m2v2B1First139
    change (m2v2B1BlkBatch_0 ++ m2v2B1BlkBatch_4 ++ m2v2B1BlkBatch_8 ++ m2v2B1BlkBatch_12 ++ m2v2B1BlkBatch_16 ++ m2v2B1BlkBatch_20 ++ m2v2B1BlkBatch_24 ++ m2v2B1BlkBatch_28 ++ m2v2B1BlkBatch_32 ++ m2v2B1BlkBatch_36 ++ m2v2B1BlkBatch_40 ++ m2v2B1BlkBatch_44 ++ m2v2B1BlkBatch_48 ++ m2v2B1BlkBatch_52 ++ m2v2B1BlkBatch_56 ++ m2v2B1BlkBatch_60 ++ m2v2B1BlkBatch_64 ++ m2v2B1BlkBatch_68 ++ m2v2B1BlkBatch_72 ++ m2v2B1BlkBatch_76 ++ m2v2B1BlkBatch_80 ++ m2v2B1BlkBatch_84 ++ m2v2B1BlkBatch_88 ++ m2v2B1BlkBatch_92 ++ m2v2B1BlkBatch_96 ++ m2v2B1BlkBatch_100 ++ m2v2B1BlkBatch_104 ++ m2v2B1BlkBatch_108 ++ m2v2B1BlkBatch_112 ++ m2v2B1BlkBatch_116 ++ m2v2B1BlkBatch_120 ++ m2v2B1BlkBatch_124 ++ m2v2B1BlkBatch_128 ++ m2v2B1BlkBatch_132 ++ m2v2B1BlkBatch_136 ++ [m2v2B1PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_0 = m2v2B1ShaSt_36
    simp only [List.foldl_append, m2v2B1ShaBatch_ok_0, m2v2B1ShaBatch_ok_1, m2v2B1ShaBatch_ok_2, m2v2B1ShaBatch_ok_3, m2v2B1ShaBatch_ok_4, m2v2B1ShaBatch_ok_5, m2v2B1ShaBatch_ok_6, m2v2B1ShaBatch_ok_7, m2v2B1ShaBatch_ok_8, m2v2B1ShaBatch_ok_9, m2v2B1ShaBatch_ok_10, m2v2B1ShaBatch_ok_11, m2v2B1ShaBatch_ok_12, m2v2B1ShaBatch_ok_13, m2v2B1ShaBatch_ok_14, m2v2B1ShaBatch_ok_15, m2v2B1ShaBatch_ok_16, m2v2B1ShaBatch_ok_17, m2v2B1ShaBatch_ok_18, m2v2B1ShaBatch_ok_19, m2v2B1ShaBatch_ok_20, m2v2B1ShaBatch_ok_21, m2v2B1ShaBatch_ok_22, m2v2B1ShaBatch_ok_23, m2v2B1ShaBatch_ok_24, m2v2B1ShaBatch_ok_25, m2v2B1ShaBatch_ok_26, m2v2B1ShaBatch_ok_27, m2v2B1ShaBatch_ok_28, m2v2B1ShaBatch_ok_29, m2v2B1ShaBatch_ok_30, m2v2B1ShaBatch_ok_31, m2v2B1ShaBatch_ok_32, m2v2B1ShaBatch_ok_33, m2v2B1ShaBatch_ok_34, m2v2B1ShaBatch_ok_35]
  dsimp only; rw [hfold]; decide
end CashVM.WhirM2Blake3V2Bytes
