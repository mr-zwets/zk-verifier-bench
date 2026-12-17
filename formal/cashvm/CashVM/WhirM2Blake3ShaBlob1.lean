import CashVM.WhirM2Blake3ShaBlob1A
namespace CashVM.WhirM2Blake3Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_18 : m2Blob1BlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_18 = m2Blob1ShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_19 : m2Blob1BlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_19 = m2Blob1ShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_20 : m2Blob1BlkBatch_80.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_20 = m2Blob1ShaSt_21 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_21 : m2Blob1BlkBatch_84.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_21 = m2Blob1ShaSt_22 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_22 : m2Blob1BlkBatch_88.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_22 = m2Blob1ShaSt_23 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_23 : m2Blob1BlkBatch_92.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_23 = m2Blob1ShaSt_24 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_24 : m2Blob1BlkBatch_96.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_24 = m2Blob1ShaSt_25 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_25 : m2Blob1BlkBatch_100.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_25 = m2Blob1ShaSt_26 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_26 : m2Blob1BlkBatch_104.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_26 = m2Blob1ShaSt_27 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_27 : m2Blob1BlkBatch_108.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_27 = m2Blob1ShaSt_28 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_28 : m2Blob1BlkBatch_112.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_28 = m2Blob1ShaSt_29 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_29 : m2Blob1BlkBatch_116.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_29 = m2Blob1ShaSt_30 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_30 : m2Blob1BlkBatch_120.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_30 = m2Blob1ShaSt_31 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_31 : m2Blob1BlkBatch_124.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_31 = m2Blob1ShaSt_32 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_32 : m2Blob1BlkBatch_128.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_32 = m2Blob1ShaSt_33 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_33 : m2Blob1BlkBatch_132.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_33 = m2Blob1ShaSt_34 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_34 : m2Blob1BlkBatch_136.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_34 = m2Blob1ShaSt_35 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_35 : m2Blob1BlkBatch_140.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_35 = m2Blob1ShaSt_36 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob1ShaBatch_ok_36 : [m2Blob1Blk_144, m2Blob1Blk_145, m2Blob1PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_36 = m2Blob1ShaSt_37 := by decide
private theorem m2Blob1_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 55) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 0 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 55).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 55 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 56 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (55 + 1) = 56 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : (56 : Nat) ≤ 56 := by decide
  simp only [hle, ↓reduceIte, Nat.sub_self, Array.append_assoc]
private def m2Blob1ShaChunks : List (Array UInt8) := m2Blob1First146 ++ [m2Blob1PadBlk]
set_option maxRecDepth 20000 in
private theorem m2Blob1ShaChunks_len : ∀ c ∈ m2Blob1ShaChunks, c.size = 64 := by
  have hall : m2Blob1ShaChunks.all (fun c => c.size == 64) = true := by
    unfold m2Blob1ShaChunks m2Blob1First146 m2Blob1First144; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 20000 in
private theorem m2Blob1First146_size : (flattenChunks m2Blob1First146).size = 9344 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 20000 in
private theorem m2Blob1Pad_eq : (m2Blob1Last55.push 0x80) ++ (List.replicate 0 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((9344 + 55).toUInt64 * 8)).toArray = m2Blob1PadBlk := by decide
private theorem m2Blob1ShaChunks_flat : flattenChunks m2Blob1ShaChunks = Sha256.padBytes whirM2Blake3_blob1.data := by
  change flattenChunks (m2Blob1First146 ++ [m2Blob1PadBlk]) = Sha256.padBytes (flattenChunks (m2Blob1First146 ++ [m2Blob1Last55]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks m2Blob1First146).size % 64 = 0 := by rw [m2Blob1First146_size]
  have hlast : m2Blob1Last55.size = 55 := by decide
  rw [m2Blob1_padBytes_append_last (flattenChunks m2Blob1First146) m2Blob1Last55 hpre hlast, m2Blob1First146_size, m2Blob1Pad_eq]
theorem whirM2Blake3_sha256_blob1 : Sha256.sha256 whirM2Blake3_blob1 = whirM2Blake3_blob1Hash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks whirM2Blake3_blob1.data m2Blob1ShaChunks m2Blob1ShaChunks_len m2Blob1ShaChunks_flat]
  have hfold : m2Blob1ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = m2Blob1ShaSt_37 := by
    unfold m2Blob1ShaChunks m2Blob1First146 m2Blob1First144
    change (m2Blob1BlkBatch_0 ++ m2Blob1BlkBatch_4 ++ m2Blob1BlkBatch_8 ++ m2Blob1BlkBatch_12 ++ m2Blob1BlkBatch_16 ++ m2Blob1BlkBatch_20 ++ m2Blob1BlkBatch_24 ++ m2Blob1BlkBatch_28 ++ m2Blob1BlkBatch_32 ++ m2Blob1BlkBatch_36 ++ m2Blob1BlkBatch_40 ++ m2Blob1BlkBatch_44 ++ m2Blob1BlkBatch_48 ++ m2Blob1BlkBatch_52 ++ m2Blob1BlkBatch_56 ++ m2Blob1BlkBatch_60 ++ m2Blob1BlkBatch_64 ++ m2Blob1BlkBatch_68 ++ m2Blob1BlkBatch_72 ++ m2Blob1BlkBatch_76 ++ m2Blob1BlkBatch_80 ++ m2Blob1BlkBatch_84 ++ m2Blob1BlkBatch_88 ++ m2Blob1BlkBatch_92 ++ m2Blob1BlkBatch_96 ++ m2Blob1BlkBatch_100 ++ m2Blob1BlkBatch_104 ++ m2Blob1BlkBatch_108 ++ m2Blob1BlkBatch_112 ++ m2Blob1BlkBatch_116 ++ m2Blob1BlkBatch_120 ++ m2Blob1BlkBatch_124 ++ m2Blob1BlkBatch_128 ++ m2Blob1BlkBatch_132 ++ m2Blob1BlkBatch_136 ++ m2Blob1BlkBatch_140 ++ [m2Blob1Blk_144, m2Blob1Blk_145, m2Blob1PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob1ShaSt_0 = m2Blob1ShaSt_37
    simp only [List.foldl_append, m2Blob1ShaBatch_ok_0, m2Blob1ShaBatch_ok_1, m2Blob1ShaBatch_ok_2, m2Blob1ShaBatch_ok_3, m2Blob1ShaBatch_ok_4, m2Blob1ShaBatch_ok_5, m2Blob1ShaBatch_ok_6, m2Blob1ShaBatch_ok_7, m2Blob1ShaBatch_ok_8, m2Blob1ShaBatch_ok_9, m2Blob1ShaBatch_ok_10, m2Blob1ShaBatch_ok_11, m2Blob1ShaBatch_ok_12, m2Blob1ShaBatch_ok_13, m2Blob1ShaBatch_ok_14, m2Blob1ShaBatch_ok_15, m2Blob1ShaBatch_ok_16, m2Blob1ShaBatch_ok_17, m2Blob1ShaBatch_ok_18, m2Blob1ShaBatch_ok_19, m2Blob1ShaBatch_ok_20, m2Blob1ShaBatch_ok_21, m2Blob1ShaBatch_ok_22, m2Blob1ShaBatch_ok_23, m2Blob1ShaBatch_ok_24, m2Blob1ShaBatch_ok_25, m2Blob1ShaBatch_ok_26, m2Blob1ShaBatch_ok_27, m2Blob1ShaBatch_ok_28, m2Blob1ShaBatch_ok_29, m2Blob1ShaBatch_ok_30, m2Blob1ShaBatch_ok_31, m2Blob1ShaBatch_ok_32, m2Blob1ShaBatch_ok_33, m2Blob1ShaBatch_ok_34, m2Blob1ShaBatch_ok_35, m2Blob1ShaBatch_ok_36]
  dsimp only; rw [hfold]; decide
end CashVM.WhirM2Blake3Bytes
