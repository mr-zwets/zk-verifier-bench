import CashVM.Plonky3D28ShaBlob1A
namespace CashVM.Plonky3D28Bytes
open CashVM CashVM.WhirD13Bytes
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_16 : p3Blob1BlkBatch_64.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_16 = p3Blob1ShaSt_17 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_17 : p3Blob1BlkBatch_68.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_17 = p3Blob1ShaSt_18 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_18 : p3Blob1BlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_18 = p3Blob1ShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_19 : p3Blob1BlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_19 = p3Blob1ShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_20 : p3Blob1BlkBatch_80.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_20 = p3Blob1ShaSt_21 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_21 : p3Blob1BlkBatch_84.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_21 = p3Blob1ShaSt_22 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_22 : p3Blob1BlkBatch_88.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_22 = p3Blob1ShaSt_23 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_23 : p3Blob1BlkBatch_92.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_23 = p3Blob1ShaSt_24 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_24 : p3Blob1BlkBatch_96.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_24 = p3Blob1ShaSt_25 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_25 : p3Blob1BlkBatch_100.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_25 = p3Blob1ShaSt_26 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_26 : p3Blob1BlkBatch_104.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_26 = p3Blob1ShaSt_27 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_27 : p3Blob1BlkBatch_108.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_27 = p3Blob1ShaSt_28 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_28 : p3Blob1BlkBatch_112.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_28 = p3Blob1ShaSt_29 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_29 : p3Blob1BlkBatch_116.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_29 = p3Blob1ShaSt_30 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_30 : p3Blob1BlkBatch_120.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_30 = p3Blob1ShaSt_31 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_31 : [p3Blob1Blk_124, p3Blob1Blk_125, p3Blob1PadBlk0, p3Blob1PadBlk1].foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_31 = p3Blob1ShaSt_32 := by decide
private theorem p3Blob1_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 58) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 61 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 58).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 58 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 59 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (58 + 1) = 59 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : ¬ ((59 : Nat) ≤ 56) := by decide
  simp only [hle, ↓reduceIte, Array.append_assoc]
private def p3Blob1ShaChunks : List (Array UInt8) := p3Blob1First126 ++ [p3Blob1PadBlk0, p3Blob1PadBlk1]
set_option maxRecDepth 20000 in
private theorem p3Blob1ShaChunks_len : ∀ c ∈ p3Blob1ShaChunks, c.size = 64 := by
  have hall : p3Blob1ShaChunks.all (fun c => c.size == 64) = true := by
    unfold p3Blob1ShaChunks p3Blob1First126 p3Blob1First124; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 20000 in
private theorem p3Blob1First126_size : (flattenChunks p3Blob1First126).size = 8064 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 20000 in
private theorem p3Blob1Pad_eq : (p3Blob1Last58.push 0x80) ++ (List.replicate 61 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((8064 + 58).toUInt64 * 8)).toArray = p3Blob1PadBlk0 ++ p3Blob1PadBlk1 := by decide
private theorem p3Blob1ShaChunks_flat : flattenChunks p3Blob1ShaChunks = Sha256.padBytes (plonky3D28_blob1).data := by
  change flattenChunks (p3Blob1First126 ++ [p3Blob1PadBlk0, p3Blob1PadBlk1]) = Sha256.padBytes (flattenChunks (p3Blob1First126 ++ [p3Blob1Last58]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton]
  have hpair : flattenChunks [p3Blob1PadBlk0, p3Blob1PadBlk1] = p3Blob1PadBlk0 ++ p3Blob1PadBlk1 := by
    change flattenChunks ([p3Blob1PadBlk0] ++ [p3Blob1PadBlk1]) = _
    rw [p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  rw [hpair]
  have hpre : (flattenChunks p3Blob1First126).size % 64 = 0 := by rw [p3Blob1First126_size]
  have hlast : p3Blob1Last58.size = 58 := by decide
  rw [p3Blob1_padBytes_append_last (flattenChunks p3Blob1First126) p3Blob1Last58 hpre hlast, p3Blob1First126_size, p3Blob1Pad_eq]
theorem plonky3D28_sha256_blob1 : Sha256.sha256 (plonky3D28_blob1) = plonky3D28_codeHash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks (plonky3D28_blob1).data p3Blob1ShaChunks p3Blob1ShaChunks_len p3Blob1ShaChunks_flat]
  have hfold : p3Blob1ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = p3Blob1ShaSt_32 := by
    unfold p3Blob1ShaChunks p3Blob1First126 p3Blob1First124
    change (p3Blob1BlkBatch_0 ++ p3Blob1BlkBatch_4 ++ p3Blob1BlkBatch_8 ++ p3Blob1BlkBatch_12 ++ p3Blob1BlkBatch_16 ++ p3Blob1BlkBatch_20 ++ p3Blob1BlkBatch_24 ++ p3Blob1BlkBatch_28 ++ p3Blob1BlkBatch_32 ++ p3Blob1BlkBatch_36 ++ p3Blob1BlkBatch_40 ++ p3Blob1BlkBatch_44 ++ p3Blob1BlkBatch_48 ++ p3Blob1BlkBatch_52 ++ p3Blob1BlkBatch_56 ++ p3Blob1BlkBatch_60 ++ p3Blob1BlkBatch_64 ++ p3Blob1BlkBatch_68 ++ p3Blob1BlkBatch_72 ++ p3Blob1BlkBatch_76 ++ p3Blob1BlkBatch_80 ++ p3Blob1BlkBatch_84 ++ p3Blob1BlkBatch_88 ++ p3Blob1BlkBatch_92 ++ p3Blob1BlkBatch_96 ++ p3Blob1BlkBatch_100 ++ p3Blob1BlkBatch_104 ++ p3Blob1BlkBatch_108 ++ p3Blob1BlkBatch_112 ++ p3Blob1BlkBatch_116 ++ p3Blob1BlkBatch_120 ++ [p3Blob1Blk_124, p3Blob1Blk_125, p3Blob1PadBlk0, p3Blob1PadBlk1]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_0 = p3Blob1ShaSt_32
    simp only [List.foldl_append, p3Blob1ShaBatch_ok_0, p3Blob1ShaBatch_ok_1, p3Blob1ShaBatch_ok_2, p3Blob1ShaBatch_ok_3, p3Blob1ShaBatch_ok_4, p3Blob1ShaBatch_ok_5, p3Blob1ShaBatch_ok_6, p3Blob1ShaBatch_ok_7, p3Blob1ShaBatch_ok_8, p3Blob1ShaBatch_ok_9, p3Blob1ShaBatch_ok_10, p3Blob1ShaBatch_ok_11, p3Blob1ShaBatch_ok_12, p3Blob1ShaBatch_ok_13, p3Blob1ShaBatch_ok_14, p3Blob1ShaBatch_ok_15, p3Blob1ShaBatch_ok_16, p3Blob1ShaBatch_ok_17, p3Blob1ShaBatch_ok_18, p3Blob1ShaBatch_ok_19, p3Blob1ShaBatch_ok_20, p3Blob1ShaBatch_ok_21, p3Blob1ShaBatch_ok_22, p3Blob1ShaBatch_ok_23, p3Blob1ShaBatch_ok_24, p3Blob1ShaBatch_ok_25, p3Blob1ShaBatch_ok_26, p3Blob1ShaBatch_ok_27, p3Blob1ShaBatch_ok_28, p3Blob1ShaBatch_ok_29, p3Blob1ShaBatch_ok_30, p3Blob1ShaBatch_ok_31]
  dsimp only; rw [hfold]; decide
end CashVM.Plonky3D28Bytes
