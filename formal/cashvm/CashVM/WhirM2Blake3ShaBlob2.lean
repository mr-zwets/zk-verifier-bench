import CashVM.WhirM2Blake3Bytes
namespace CashVM.WhirM2Blake3Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
def m2Blob2PadBlk : Array UInt8 := #[0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x7c, 0x7e, 0x77, 0x88, 0x51, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa6, 0x88]
def m2Blob2ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def m2Blob2ShaSt_1 : Array UInt32 := #[0xe6f9f363, 0xfce91733, 0xb0eb9d27, 0x084ce30f, 0x76f8693e, 0xec90b093, 0x5fdb5c2d, 0xa548e6d4]
def m2Blob2ShaSt_2 : Array UInt32 := #[0xa6c19a00, 0x91bcf9f4, 0x87b5d135, 0x8ce6976b, 0xb52eb0ec, 0xf493c748, 0x9e24c40f, 0xd09bcb08]
def m2Blob2ShaSt_3 : Array UInt32 := #[0x5cf81eab, 0x29332c2e, 0xcbb7f3c4, 0x6658ccaf, 0x403e4f9e, 0x37effa0b, 0x87c2f196, 0x71ec5a15]
def m2Blob2ShaSt_4 : Array UInt32 := #[0xcd75c263, 0x116ad9c2, 0x0aac5886, 0xad44d5c1, 0x9d65fade, 0xeba038ab, 0x721af11c, 0xbce5c838]
def m2Blob2ShaSt_5 : Array UInt32 := #[0x325a8ced, 0xcce83cb5, 0xa1ff87fb, 0x33dbbb53, 0x33445436, 0x060ce4e9, 0x38a62b39, 0x8f900311]
def m2Blob2ShaSt_6 : Array UInt32 := #[0x2fe6da72, 0x8fc1da7e, 0x823ec93b, 0xa600477c, 0xf2c29233, 0x0c4ebab1, 0x4dabd9da, 0x5c196815]
def m2Blob2ShaSt_7 : Array UInt32 := #[0xc7fd89a4, 0x6c352a2c, 0xa6536b5b, 0xc88abbbd, 0xb649ce3c, 0x885aae4b, 0xa2f89010, 0x78f5b4f6]
def m2Blob2ShaSt_8 : Array UInt32 := #[0x892aaabd, 0x9ed88c7f, 0xbc7d0b31, 0xfc7485f1, 0x8a6803c3, 0x31854c96, 0x6e83fdf5, 0x49965c07]
def m2Blob2ShaSt_9 : Array UInt32 := #[0x2f31eaf5, 0x5c73021c, 0x50d319b1, 0x673dbe00, 0x8fea9095, 0x18a0d322, 0x87d6e876, 0x0710f8e1]
def m2Blob2ShaSt_10 : Array UInt32 := #[0xfb6fa4f7, 0x5074e2b2, 0x870d5ad1, 0xd5ef3233, 0xe5e202b2, 0x451dde3e, 0x9275b407, 0x1a98a5ee]
def m2Blob2ShaSt_11 : Array UInt32 := #[0xeb4f53de, 0x7c9c2f51, 0x3cad1b8e, 0x83380eeb, 0x6fccdf1f, 0x2850a976, 0x9beea884, 0x816e37b7]
def m2Blob2ShaSt_12 : Array UInt32 := #[0xf318f23c, 0x86bbc990, 0xfda72354, 0x57b76945, 0x345f2e2d, 0x22d2e0cd, 0x4805cfc7, 0x2cc259e4]
def m2Blob2ShaSt_13 : Array UInt32 := #[0x3c243ed2, 0xae10811e, 0xce38fb08, 0x9039c84d, 0xca2bedd5, 0x835f0ff4, 0x195f5065, 0x2d440562]
def m2Blob2ShaSt_14 : Array UInt32 := #[0x861a96db, 0xe0e85040, 0x5c1df46b, 0x9a6f9706, 0xb81de1d9, 0x45e1d58a, 0xa48e7aea, 0xd9a3d8eb]
def m2Blob2ShaSt_15 : Array UInt32 := #[0x0d8300b2, 0x73e24385, 0xa8c393d0, 0xfbe19e3b, 0xfe3b52d3, 0x0b32e8ce, 0x3e8e3581, 0xd9186dc1]
def m2Blob2ShaSt_16 : Array UInt32 := #[0xc2e68f42, 0xc6833b9a, 0xc96c025e, 0x309c07d5, 0x5a81b842, 0xe4c293d0, 0x88cac727, 0x6f70bcaf]
def m2Blob2ShaSt_17 : Array UInt32 := #[0x95625115, 0x04a431c0, 0xf61b65d2, 0x6194fb75, 0x244ec414, 0xc68db597, 0xcd8b4918, 0x073dcfa9]
def m2Blob2ShaSt_18 : Array UInt32 := #[0x827fc652, 0xf9a9ed25, 0xd18ccd89, 0xe3e5dc7f, 0xfd1164f3, 0x40b55977, 0x90838983, 0x96d24e3e]
def m2Blob2ShaSt_19 : Array UInt32 := #[0x2e1d0890, 0xf43d16a2, 0xe58a9803, 0x9624eb50, 0x5de86eaf, 0x211d8d31, 0x05e04495, 0x3a12c149]
def m2Blob2ShaSt_20 : Array UInt32 := #[0xf0265c7c, 0x99de1312, 0x3544502b, 0x78647568, 0x50111f95, 0x35b1c5ab, 0xc6a49ae0, 0x1afe302d]
def m2Blob2ShaSt_21 : Array UInt32 := #[0x4e32c8d5, 0xc0bfcc51, 0x43dd1de9, 0xe7b25077, 0xa281a663, 0xa635b220, 0x1033d226, 0xd4390003]
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_0 : m2Blob2BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_0 = m2Blob2ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_1 : m2Blob2BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_1 = m2Blob2ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_2 : m2Blob2BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_2 = m2Blob2ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_3 : m2Blob2BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_3 = m2Blob2ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_4 : m2Blob2BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_4 = m2Blob2ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_5 : m2Blob2BlkBatch_20.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_5 = m2Blob2ShaSt_6 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_6 : m2Blob2BlkBatch_24.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_6 = m2Blob2ShaSt_7 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_7 : m2Blob2BlkBatch_28.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_7 = m2Blob2ShaSt_8 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_8 : m2Blob2BlkBatch_32.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_8 = m2Blob2ShaSt_9 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_9 : m2Blob2BlkBatch_36.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_9 = m2Blob2ShaSt_10 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_10 : m2Blob2BlkBatch_40.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_10 = m2Blob2ShaSt_11 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_11 : m2Blob2BlkBatch_44.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_11 = m2Blob2ShaSt_12 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_12 : m2Blob2BlkBatch_48.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_12 = m2Blob2ShaSt_13 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_13 : m2Blob2BlkBatch_52.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_13 = m2Blob2ShaSt_14 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_14 : m2Blob2BlkBatch_56.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_14 = m2Blob2ShaSt_15 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_15 : m2Blob2BlkBatch_60.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_15 = m2Blob2ShaSt_16 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_16 : m2Blob2BlkBatch_64.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_16 = m2Blob2ShaSt_17 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_17 : m2Blob2BlkBatch_68.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_17 = m2Blob2ShaSt_18 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_18 : m2Blob2BlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_18 = m2Blob2ShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_19 : m2Blob2BlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_19 = m2Blob2ShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem m2Blob2ShaBatch_ok_20 : [m2Blob2Blk_80, m2Blob2Blk_81, m2Blob2Blk_82, m2Blob2PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_20 = m2Blob2ShaSt_21 := by decide
private theorem m2Blob2_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 17) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 38 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 17).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 17 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 18 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (17 + 1) = 18 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : (18 : Nat) ≤ 56 := by decide
  simp only [hle, ↓reduceIte, Array.append_assoc]
private def m2Blob2ShaChunks : List (Array UInt8) := m2Blob2First83 ++ [m2Blob2PadBlk]
set_option maxRecDepth 20000 in
private theorem m2Blob2ShaChunks_len : ∀ c ∈ m2Blob2ShaChunks, c.size = 64 := by
  have hall : m2Blob2ShaChunks.all (fun c => c.size == 64) = true := by
    unfold m2Blob2ShaChunks m2Blob2First83 m2Blob2First80; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 20000 in
private theorem m2Blob2First83_size : (flattenChunks m2Blob2First83).size = 5312 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 20000 in
private theorem m2Blob2Pad_eq : (m2Blob2Last17.push 0x80) ++ (List.replicate 38 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((5312 + 17).toUInt64 * 8)).toArray = m2Blob2PadBlk := by decide
private theorem m2Blob2ShaChunks_flat : flattenChunks m2Blob2ShaChunks = Sha256.padBytes whirM2Blake3_blob2.data := by
  change flattenChunks (m2Blob2First83 ++ [m2Blob2PadBlk]) = Sha256.padBytes (flattenChunks (m2Blob2First83 ++ [m2Blob2Last17]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks m2Blob2First83).size % 64 = 0 := by rw [m2Blob2First83_size]
  have hlast : m2Blob2Last17.size = 17 := by decide
  rw [m2Blob2_padBytes_append_last (flattenChunks m2Blob2First83) m2Blob2Last17 hpre hlast, m2Blob2First83_size, m2Blob2Pad_eq]
theorem whirM2Blake3_sha256_blob2 : Sha256.sha256 whirM2Blake3_blob2 = whirM2Blake3_blob2Hash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks whirM2Blake3_blob2.data m2Blob2ShaChunks m2Blob2ShaChunks_len m2Blob2ShaChunks_flat]
  have hfold : m2Blob2ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = m2Blob2ShaSt_21 := by
    unfold m2Blob2ShaChunks m2Blob2First83 m2Blob2First80
    change (m2Blob2BlkBatch_0 ++ m2Blob2BlkBatch_4 ++ m2Blob2BlkBatch_8 ++ m2Blob2BlkBatch_12 ++ m2Blob2BlkBatch_16 ++ m2Blob2BlkBatch_20 ++ m2Blob2BlkBatch_24 ++ m2Blob2BlkBatch_28 ++ m2Blob2BlkBatch_32 ++ m2Blob2BlkBatch_36 ++ m2Blob2BlkBatch_40 ++ m2Blob2BlkBatch_44 ++ m2Blob2BlkBatch_48 ++ m2Blob2BlkBatch_52 ++ m2Blob2BlkBatch_56 ++ m2Blob2BlkBatch_60 ++ m2Blob2BlkBatch_64 ++ m2Blob2BlkBatch_68 ++ m2Blob2BlkBatch_72 ++ m2Blob2BlkBatch_76 ++ [m2Blob2Blk_80, m2Blob2Blk_81, m2Blob2Blk_82, m2Blob2PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2Blob2ShaSt_0 = m2Blob2ShaSt_21
    simp only [List.foldl_append, m2Blob2ShaBatch_ok_0, m2Blob2ShaBatch_ok_1, m2Blob2ShaBatch_ok_2, m2Blob2ShaBatch_ok_3, m2Blob2ShaBatch_ok_4, m2Blob2ShaBatch_ok_5, m2Blob2ShaBatch_ok_6, m2Blob2ShaBatch_ok_7, m2Blob2ShaBatch_ok_8, m2Blob2ShaBatch_ok_9, m2Blob2ShaBatch_ok_10, m2Blob2ShaBatch_ok_11, m2Blob2ShaBatch_ok_12, m2Blob2ShaBatch_ok_13, m2Blob2ShaBatch_ok_14, m2Blob2ShaBatch_ok_15, m2Blob2ShaBatch_ok_16, m2Blob2ShaBatch_ok_17, m2Blob2ShaBatch_ok_18, m2Blob2ShaBatch_ok_19, m2Blob2ShaBatch_ok_20]
  dsimp only; rw [hfold]; decide
end CashVM.WhirM2Blake3Bytes
