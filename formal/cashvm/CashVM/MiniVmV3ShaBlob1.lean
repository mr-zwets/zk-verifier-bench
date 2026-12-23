import CashVM.MiniVmV3ShaBlob1A
namespace CashVM.MiniVmV3Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_18 : mv3Blob1BlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_18 = mv3Blob1ShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_19 : mv3Blob1BlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_19 = mv3Blob1ShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_20 : mv3Blob1BlkBatch_80.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_20 = mv3Blob1ShaSt_21 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_21 : mv3Blob1BlkBatch_84.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_21 = mv3Blob1ShaSt_22 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_22 : mv3Blob1BlkBatch_88.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_22 = mv3Blob1ShaSt_23 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_23 : mv3Blob1BlkBatch_92.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_23 = mv3Blob1ShaSt_24 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_24 : mv3Blob1BlkBatch_96.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_24 = mv3Blob1ShaSt_25 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_25 : mv3Blob1BlkBatch_100.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_25 = mv3Blob1ShaSt_26 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_26 : mv3Blob1BlkBatch_104.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_26 = mv3Blob1ShaSt_27 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_27 : mv3Blob1BlkBatch_108.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_27 = mv3Blob1ShaSt_28 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_28 : mv3Blob1BlkBatch_112.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_28 = mv3Blob1ShaSt_29 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_29 : mv3Blob1BlkBatch_116.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_29 = mv3Blob1ShaSt_30 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_30 : mv3Blob1BlkBatch_120.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_30 = mv3Blob1ShaSt_31 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_31 : mv3Blob1BlkBatch_124.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_31 = mv3Blob1ShaSt_32 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_32 : mv3Blob1BlkBatch_128.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_32 = mv3Blob1ShaSt_33 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_33 : mv3Blob1BlkBatch_132.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_33 = mv3Blob1ShaSt_34 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_34 : mv3Blob1BlkBatch_136.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_34 = mv3Blob1ShaSt_35 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_35 : [mv3Blob1PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_35 = mv3Blob1ShaSt_36 := by decide
private theorem mv3Blob1_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 7) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 48 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 7).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 7 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 8 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (7 + 1) = 8 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : (8 : Nat) ≤ 56 := by decide
  simp only [hle, ↓reduceIte, show (56 : Nat) - 8 = 48 by decide, Array.append_assoc]
private def mv3Blob1ShaChunks : List (Array UInt8) := mv3Blob1First140 ++ [mv3Blob1PadBlk]
set_option maxRecDepth 20000 in
private theorem mv3Blob1ShaChunks_len : ∀ c ∈ mv3Blob1ShaChunks, c.size = 64 := by
  have hall : mv3Blob1ShaChunks.all (fun c => c.size == 64) = true := by
    unfold mv3Blob1ShaChunks mv3Blob1First140; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 20000 in
private theorem mv3Blob1First140_size : (flattenChunks mv3Blob1First140).size = 8960 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 20000 in
private theorem mv3Blob1Pad_eq : (mv3Blob1Last7.push 0x80) ++ (List.replicate 48 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((8960 + 7).toUInt64 * 8)).toArray = mv3Blob1PadBlk := by decide
private theorem mv3Blob1ShaChunks_flat : flattenChunks mv3Blob1ShaChunks = Sha256.padBytes miniVmV3_blob1.data := by
  change flattenChunks (mv3Blob1First140 ++ [mv3Blob1PadBlk]) = Sha256.padBytes (flattenChunks (mv3Blob1First140 ++ [mv3Blob1Last7]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks mv3Blob1First140).size % 64 = 0 := by rw [mv3Blob1First140_size]
  have hlast : mv3Blob1Last7.size = 7 := by decide
  rw [mv3Blob1_padBytes_append_last (flattenChunks mv3Blob1First140) mv3Blob1Last7 hpre hlast, mv3Blob1First140_size, mv3Blob1Pad_eq]
theorem miniVmV3_sha256_blob1 : Sha256.sha256 miniVmV3_blob1 = miniVmV3_codeHash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks miniVmV3_blob1.data mv3Blob1ShaChunks mv3Blob1ShaChunks_len mv3Blob1ShaChunks_flat]
  have hfold : mv3Blob1ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = mv3Blob1ShaSt_36 := by
    unfold mv3Blob1ShaChunks mv3Blob1First140
    change (mv3Blob1BlkBatch_0 ++ mv3Blob1BlkBatch_4 ++ mv3Blob1BlkBatch_8 ++ mv3Blob1BlkBatch_12 ++ mv3Blob1BlkBatch_16 ++ mv3Blob1BlkBatch_20 ++ mv3Blob1BlkBatch_24 ++ mv3Blob1BlkBatch_28 ++ mv3Blob1BlkBatch_32 ++ mv3Blob1BlkBatch_36 ++ mv3Blob1BlkBatch_40 ++ mv3Blob1BlkBatch_44 ++ mv3Blob1BlkBatch_48 ++ mv3Blob1BlkBatch_52 ++ mv3Blob1BlkBatch_56 ++ mv3Blob1BlkBatch_60 ++ mv3Blob1BlkBatch_64 ++ mv3Blob1BlkBatch_68 ++ mv3Blob1BlkBatch_72 ++ mv3Blob1BlkBatch_76 ++ mv3Blob1BlkBatch_80 ++ mv3Blob1BlkBatch_84 ++ mv3Blob1BlkBatch_88 ++ mv3Blob1BlkBatch_92 ++ mv3Blob1BlkBatch_96 ++ mv3Blob1BlkBatch_100 ++ mv3Blob1BlkBatch_104 ++ mv3Blob1BlkBatch_108 ++ mv3Blob1BlkBatch_112 ++ mv3Blob1BlkBatch_116 ++ mv3Blob1BlkBatch_120 ++ mv3Blob1BlkBatch_124 ++ mv3Blob1BlkBatch_128 ++ mv3Blob1BlkBatch_132 ++ mv3Blob1BlkBatch_136 ++ [mv3Blob1PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_0 = mv3Blob1ShaSt_36
    simp only [List.foldl_append, mv3Blob1ShaBatch_ok_0, mv3Blob1ShaBatch_ok_1, mv3Blob1ShaBatch_ok_2, mv3Blob1ShaBatch_ok_3, mv3Blob1ShaBatch_ok_4, mv3Blob1ShaBatch_ok_5, mv3Blob1ShaBatch_ok_6, mv3Blob1ShaBatch_ok_7, mv3Blob1ShaBatch_ok_8, mv3Blob1ShaBatch_ok_9, mv3Blob1ShaBatch_ok_10, mv3Blob1ShaBatch_ok_11, mv3Blob1ShaBatch_ok_12, mv3Blob1ShaBatch_ok_13, mv3Blob1ShaBatch_ok_14, mv3Blob1ShaBatch_ok_15, mv3Blob1ShaBatch_ok_16, mv3Blob1ShaBatch_ok_17, mv3Blob1ShaBatch_ok_18, mv3Blob1ShaBatch_ok_19, mv3Blob1ShaBatch_ok_20, mv3Blob1ShaBatch_ok_21, mv3Blob1ShaBatch_ok_22, mv3Blob1ShaBatch_ok_23, mv3Blob1ShaBatch_ok_24, mv3Blob1ShaBatch_ok_25, mv3Blob1ShaBatch_ok_26, mv3Blob1ShaBatch_ok_27, mv3Blob1ShaBatch_ok_28, mv3Blob1ShaBatch_ok_29, mv3Blob1ShaBatch_ok_30, mv3Blob1ShaBatch_ok_31, mv3Blob1ShaBatch_ok_32, mv3Blob1ShaBatch_ok_33, mv3Blob1ShaBatch_ok_34, mv3Blob1ShaBatch_ok_35]
  dsimp only; rw [hfold]; decide
end CashVM.MiniVmV3Bytes
