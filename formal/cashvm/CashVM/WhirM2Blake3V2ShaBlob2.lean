import CashVM.WhirM2Blake3V2BytesAux
namespace CashVM.WhirM2Blake3V2Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
def m2v2B2PadBlk : Array UInt8 := #[0x8a, 0x01, 0x2d, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x53, 0x8a, 0x01, 0x66, 0x8a, 0x5a, 0x01, 0x3b, 0x8a, 0x6c, 0x75, 0x55, 0x8a, 0x6b, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x6c, 0x6c, 0x7c, 0x01, 0x63, 0x89, 0x01, 0x63, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa9, 0xa0]
def m2v2B2ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def m2v2B2ShaSt_1 : Array UInt32 := #[0x022e5574, 0x68a7ad77, 0xecb0f867, 0x397db98c, 0x684cc47f, 0xfbf7567c, 0x45891471, 0x27ecd227]
def m2v2B2ShaSt_2 : Array UInt32 := #[0x425d6f11, 0xa98dbf76, 0x2238ea9f, 0x359a3e20, 0x39d7075b, 0xbcdb9411, 0x3f0542b4, 0xf4618303]
def m2v2B2ShaSt_3 : Array UInt32 := #[0x391f3bf4, 0xd76c0645, 0xc1ba7f82, 0xedab3d3b, 0x4f51e348, 0x4800988b, 0x7cf8f82e, 0xbc7c7648]
def m2v2B2ShaSt_4 : Array UInt32 := #[0xa966762f, 0xb4692cfa, 0x33f1432a, 0xd9c5cf31, 0xc7967852, 0x2ff2c495, 0x202b3220, 0xaf9782ba]
def m2v2B2ShaSt_5 : Array UInt32 := #[0x0d76c071, 0x7a28fc92, 0x36f8da7f, 0xa779c739, 0xa0a7e0e8, 0x3e3c999a, 0x5e162d90, 0x06c475fc]
def m2v2B2ShaSt_6 : Array UInt32 := #[0x7b7296eb, 0x488d6d37, 0x68310940, 0xe760cb37, 0xf271d248, 0x9eda6961, 0x84af82ee, 0x820127a4]
def m2v2B2ShaSt_7 : Array UInt32 := #[0x3a4714ee, 0xf7646694, 0x6680adc3, 0x0fa0c2be, 0xef439837, 0x316f5849, 0x21880b98, 0x205dca5d]
def m2v2B2ShaSt_8 : Array UInt32 := #[0x777fb5d4, 0x5b372507, 0x477a5a7e, 0x117b5930, 0x4ffa5b08, 0xe95f343f, 0xe78487d5, 0xfa1ff703]
def m2v2B2ShaSt_9 : Array UInt32 := #[0xfb6c6eae, 0x09d50931, 0x8013d6fb, 0xa4984a87, 0xd61a4e7d, 0x94a38649, 0x451c2e3e, 0x9252eeab]
def m2v2B2ShaSt_10 : Array UInt32 := #[0xf26b2311, 0x941d2882, 0xba7a56d7, 0x6ad5ad37, 0xa0a1dc9a, 0xc49a1850, 0x28079992, 0xa093f6db]
def m2v2B2ShaSt_11 : Array UInt32 := #[0xb3d3a9bc, 0x67b1ea0c, 0xdd5ecdb4, 0x9f895a5a, 0x7a6e4587, 0x555d929c, 0xcdc96547, 0x1ebc360d]
def m2v2B2ShaSt_12 : Array UInt32 := #[0x4e65b579, 0x93e4900d, 0x81063ac1, 0x89e258f2, 0x44ac0a48, 0xfce8e322, 0xbb458487, 0x7ef84fde]
def m2v2B2ShaSt_13 : Array UInt32 := #[0x5a1b5081, 0x02d9eae5, 0x13fd73a1, 0xe8b18fcc, 0x20e49013, 0xfd375b8c, 0x804ce572, 0xe97e7d12]
def m2v2B2ShaSt_14 : Array UInt32 := #[0x25090087, 0x4d821204, 0xe58a1e16, 0x47dd0945, 0x425583b8, 0x8a8910d5, 0xb3dbc4b9, 0x04a2738d]
def m2v2B2ShaSt_15 : Array UInt32 := #[0x9141db6e, 0xcb5dbea8, 0x6189aedf, 0x1f85f107, 0xb3293b3c, 0x626f4573, 0x768da34b, 0x6029a5fc]
def m2v2B2ShaSt_16 : Array UInt32 := #[0x450da38f, 0x01be2e20, 0x23675133, 0x42b1629c, 0xe741d884, 0xec3c2e1d, 0x7633c9e1, 0x7aece084]
def m2v2B2ShaSt_17 : Array UInt32 := #[0xce6b0ef9, 0x83172613, 0xbc08417f, 0xae3ae458, 0x7bd11ed3, 0x0c0bbd75, 0x489d2b4b, 0x81f7e419]
def m2v2B2ShaSt_18 : Array UInt32 := #[0xb09e5ff1, 0xe345c8cf, 0x59f9a745, 0xdbaac6d4, 0xa9da85c3, 0x2c008311, 0xd179664f, 0x6603e978]
def m2v2B2ShaSt_19 : Array UInt32 := #[0xa55aecab, 0x4ee3c746, 0xe6d9f736, 0xcdde387f, 0xcd7a95ba, 0xb02adae3, 0x74d33bf6, 0x235d7190]
def m2v2B2ShaSt_20 : Array UInt32 := #[0x51e547b6, 0xfa7e2352, 0xcb39326a, 0x683da440, 0xc7233db1, 0x2a25d4b8, 0x07ff2203, 0x56752079]
def m2v2B2ShaSt_21 : Array UInt32 := #[0x4d2d0b20, 0x0a3913a3, 0x044f2803, 0xb414bf04, 0xf773df52, 0xd0aa9d59, 0x6724e1bb, 0xd7fd8c4d]
def m2v2B2ShaSt_22 : Array UInt32 := #[0x7afa9155, 0xfb95d698, 0xcf5289e3, 0x76844f6e, 0xe1e3f4b7, 0xe6abcb8d, 0x6cd13bba, 0x83cef30d]
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_0 : m2v2B2BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_0 = m2v2B2ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_1 : m2v2B2BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_1 = m2v2B2ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_2 : m2v2B2BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_2 = m2v2B2ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_3 : m2v2B2BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_3 = m2v2B2ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_4 : m2v2B2BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_4 = m2v2B2ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_5 : m2v2B2BlkBatch_20.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_5 = m2v2B2ShaSt_6 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_6 : m2v2B2BlkBatch_24.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_6 = m2v2B2ShaSt_7 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_7 : m2v2B2BlkBatch_28.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_7 = m2v2B2ShaSt_8 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_8 : m2v2B2BlkBatch_32.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_8 = m2v2B2ShaSt_9 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_9 : m2v2B2BlkBatch_36.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_9 = m2v2B2ShaSt_10 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_10 : m2v2B2BlkBatch_40.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_10 = m2v2B2ShaSt_11 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_11 : m2v2B2BlkBatch_44.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_11 = m2v2B2ShaSt_12 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_12 : m2v2B2BlkBatch_48.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_12 = m2v2B2ShaSt_13 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_13 : m2v2B2BlkBatch_52.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_13 = m2v2B2ShaSt_14 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_14 : m2v2B2BlkBatch_56.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_14 = m2v2B2ShaSt_15 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_15 : m2v2B2BlkBatch_60.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_15 = m2v2B2ShaSt_16 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_16 : m2v2B2BlkBatch_64.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_16 = m2v2B2ShaSt_17 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_17 : m2v2B2BlkBatch_68.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_17 = m2v2B2ShaSt_18 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_18 : m2v2B2BlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_18 = m2v2B2ShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_19 : m2v2B2BlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_19 = m2v2B2ShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_20 : m2v2B2BlkBatch_80.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_20 = m2v2B2ShaSt_21 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B2ShaBatch_ok_21 : [m2v2B2PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_21 = m2v2B2ShaSt_22 := by decide
private theorem m2v2B2_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 52) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 3 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 52).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 52 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 53 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (52 + 1) = 53 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : (53 : Nat) ≤ 56 := by decide
  simp only [hle, ↓reduceIte, show (56 : Nat) - 53 = 3 by decide, Array.append_assoc]
private def m2v2B2ShaChunks : List (Array UInt8) := m2v2B2First84 ++ [m2v2B2PadBlk]
set_option maxRecDepth 40000 in
private theorem m2v2B2ShaChunks_len : ∀ c ∈ m2v2B2ShaChunks, c.size = 64 := by
  have hall : m2v2B2ShaChunks.all (fun c => c.size == 64) = true := by
    unfold m2v2B2ShaChunks m2v2B2First84; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 40000 in
private theorem m2v2B2First84_size : (flattenChunks m2v2B2First84).size = 5376 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 40000 in
private theorem m2v2B2Pad_eq : (m2v2B2Last52.push 0x80) ++ (List.replicate 3 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((5376 + 52).toUInt64 * 8)).toArray = m2v2B2PadBlk := by decide
private theorem m2v2B2ShaChunks_flat : flattenChunks m2v2B2ShaChunks = Sha256.padBytes whirM2V2_blob2.data := by
  change flattenChunks (m2v2B2First84 ++ [m2v2B2PadBlk]) = Sha256.padBytes (flattenChunks (m2v2B2First84 ++ [m2v2B2Last52]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks m2v2B2First84).size % 64 = 0 := by rw [m2v2B2First84_size]
  have hlast : m2v2B2Last52.size = 52 := by decide
  rw [m2v2B2_padBytes_append_last (flattenChunks m2v2B2First84) m2v2B2Last52 hpre hlast, m2v2B2First84_size, m2v2B2Pad_eq]
theorem whirM2V2_sha256_blob2 : Sha256.sha256 whirM2V2_blob2 = whirM2V2_blob2Hash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks whirM2V2_blob2.data m2v2B2ShaChunks m2v2B2ShaChunks_len m2v2B2ShaChunks_flat]
  have hfold : m2v2B2ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = m2v2B2ShaSt_22 := by
    unfold m2v2B2ShaChunks m2v2B2First84
    change (m2v2B2BlkBatch_0 ++ m2v2B2BlkBatch_4 ++ m2v2B2BlkBatch_8 ++ m2v2B2BlkBatch_12 ++ m2v2B2BlkBatch_16 ++ m2v2B2BlkBatch_20 ++ m2v2B2BlkBatch_24 ++ m2v2B2BlkBatch_28 ++ m2v2B2BlkBatch_32 ++ m2v2B2BlkBatch_36 ++ m2v2B2BlkBatch_40 ++ m2v2B2BlkBatch_44 ++ m2v2B2BlkBatch_48 ++ m2v2B2BlkBatch_52 ++ m2v2B2BlkBatch_56 ++ m2v2B2BlkBatch_60 ++ m2v2B2BlkBatch_64 ++ m2v2B2BlkBatch_68 ++ m2v2B2BlkBatch_72 ++ m2v2B2BlkBatch_76 ++ m2v2B2BlkBatch_80 ++ [m2v2B2PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B2ShaSt_0 = m2v2B2ShaSt_22
    simp only [List.foldl_append, m2v2B2ShaBatch_ok_0, m2v2B2ShaBatch_ok_1, m2v2B2ShaBatch_ok_2, m2v2B2ShaBatch_ok_3, m2v2B2ShaBatch_ok_4, m2v2B2ShaBatch_ok_5, m2v2B2ShaBatch_ok_6, m2v2B2ShaBatch_ok_7, m2v2B2ShaBatch_ok_8, m2v2B2ShaBatch_ok_9, m2v2B2ShaBatch_ok_10, m2v2B2ShaBatch_ok_11, m2v2B2ShaBatch_ok_12, m2v2B2ShaBatch_ok_13, m2v2B2ShaBatch_ok_14, m2v2B2ShaBatch_ok_15, m2v2B2ShaBatch_ok_16, m2v2B2ShaBatch_ok_17, m2v2B2ShaBatch_ok_18, m2v2B2ShaBatch_ok_19, m2v2B2ShaBatch_ok_20, m2v2B2ShaBatch_ok_21]
  dsimp only; rw [hfold]; decide
end CashVM.WhirM2Blake3V2Bytes
