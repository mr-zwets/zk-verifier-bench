import CashVM.WhirM2Blake3V2BytesAux
namespace CashVM.WhirM2Blake3V2Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
def m2v2B3PadBlk : Array UInt8 := #[0x6d, 0x6c, 0x01, 0x62, 0x89, 0x01, 0x62, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x22, 0x40]
def m2v2B3ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def m2v2B3ShaSt_1 : Array UInt32 := #[0xa1550356, 0xdee2f50f, 0x1bfea498, 0xd6aea937, 0x4c686b87, 0xee698413, 0x2dce8c98, 0xc11893eb]
def m2v2B3ShaSt_2 : Array UInt32 := #[0x1082873c, 0x8bea23e1, 0x20a9fde1, 0x5a3dbd51, 0x095b8dab, 0xb9c7c5d4, 0xb0756d4d, 0xbf6fa95c]
def m2v2B3ShaSt_3 : Array UInt32 := #[0xb48edcdd, 0xead6ccc0, 0x6ae4a99a, 0xdb66ecc7, 0x7aa3940d, 0xf169eeb2, 0x1b59a8b0, 0xd0bcadaa]
def m2v2B3ShaSt_4 : Array UInt32 := #[0xa28f1c08, 0xf96b5092, 0xe22e4870, 0xc64ac5a3, 0xb8dc080f, 0x6ee76db1, 0xf9220317, 0x96b1eeee]
def m2v2B3ShaSt_5 : Array UInt32 := #[0x0cbf20f7, 0x11b767fe, 0x0df066f4, 0xb9eb0144, 0x34da2eac, 0x5c529ec7, 0xeaa0a1b0, 0x96d85f9e]
def m2v2B3ShaSt_6 : Array UInt32 := #[0xe11ed20e, 0x95131f19, 0x68429ebe, 0xa332fe31, 0xa18aab03, 0x15031f80, 0x4018852d, 0x46afb3d6]
set_option maxRecDepth 200000 in
theorem m2v2B3ShaBatch_ok_0 : m2v2B3BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_0 = m2v2B3ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B3ShaBatch_ok_1 : m2v2B3BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_1 = m2v2B3ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B3ShaBatch_ok_2 : m2v2B3BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_2 = m2v2B3ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B3ShaBatch_ok_3 : m2v2B3BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_3 = m2v2B3ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B3ShaBatch_ok_4 : m2v2B3BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_4 = m2v2B3ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B3ShaBatch_ok_5 : [m2v2B3PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_5 = m2v2B3ShaSt_6 := by decide
private theorem m2v2B3_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 8) :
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
private def m2v2B3ShaChunks : List (Array UInt8) := m2v2B3First17 ++ [m2v2B3PadBlk]
set_option maxRecDepth 40000 in
private theorem m2v2B3ShaChunks_len : ∀ c ∈ m2v2B3ShaChunks, c.size = 64 := by
  have hall : m2v2B3ShaChunks.all (fun c => c.size == 64) = true := by
    unfold m2v2B3ShaChunks m2v2B3First17; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 40000 in
private theorem m2v2B3First17_size : (flattenChunks m2v2B3First17).size = 1088 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 40000 in
private theorem m2v2B3Pad_eq : (m2v2B3Last8.push 0x80) ++ (List.replicate 47 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((1088 + 8).toUInt64 * 8)).toArray = m2v2B3PadBlk := by decide
private theorem m2v2B3ShaChunks_flat : flattenChunks m2v2B3ShaChunks = Sha256.padBytes whirM2V2_blob3.data := by
  change flattenChunks (m2v2B3First17 ++ [m2v2B3PadBlk]) = Sha256.padBytes (flattenChunks (m2v2B3First17 ++ [m2v2B3Last8]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks m2v2B3First17).size % 64 = 0 := by rw [m2v2B3First17_size]
  have hlast : m2v2B3Last8.size = 8 := by decide
  rw [m2v2B3_padBytes_append_last (flattenChunks m2v2B3First17) m2v2B3Last8 hpre hlast, m2v2B3First17_size, m2v2B3Pad_eq]
theorem whirM2V2_sha256_blob3 : Sha256.sha256 whirM2V2_blob3 = whirM2V2_blob3Hash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks whirM2V2_blob3.data m2v2B3ShaChunks m2v2B3ShaChunks_len m2v2B3ShaChunks_flat]
  have hfold : m2v2B3ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = m2v2B3ShaSt_6 := by
    unfold m2v2B3ShaChunks m2v2B3First17
    change (m2v2B3BlkBatch_0 ++ m2v2B3BlkBatch_4 ++ m2v2B3BlkBatch_8 ++ m2v2B3BlkBatch_12 ++ m2v2B3BlkBatch_16 ++ [m2v2B3PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B3ShaSt_0 = m2v2B3ShaSt_6
    simp only [List.foldl_append, m2v2B3ShaBatch_ok_0, m2v2B3ShaBatch_ok_1, m2v2B3ShaBatch_ok_2, m2v2B3ShaBatch_ok_3, m2v2B3ShaBatch_ok_4, m2v2B3ShaBatch_ok_5]
  dsimp only; rw [hfold]; decide

def m2v2B4PadBlk : Array UInt8 := #[0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x26, 0x89, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x68, 0x80]
def m2v2B4ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def m2v2B4ShaSt_1 : Array UInt32 := #[0xba5635e2, 0xb65a2122, 0x98cdde00, 0x357bbe86, 0x298a6ada, 0xc5b233f0, 0x98165b16, 0x74a540cb]
def m2v2B4ShaSt_2 : Array UInt32 := #[0x511263bb, 0x7cc3f23e, 0x80aae31d, 0xe147ad16, 0xb7dba964, 0x4d613da4, 0x61297057, 0x219902d7]
def m2v2B4ShaSt_3 : Array UInt32 := #[0x949e1360, 0xe217f696, 0x9153c038, 0x99878ce8, 0x93b2a30a, 0x63492d13, 0x00cf731d, 0x93fe0498]
def m2v2B4ShaSt_4 : Array UInt32 := #[0x7ec2fbbc, 0x2cf9dbf8, 0x9edb46f3, 0x77dd8cc1, 0x86d6ba95, 0xc3755df2, 0x4238474d, 0x40071106]
def m2v2B4ShaSt_5 : Array UInt32 := #[0x089cb7f7, 0xcdf914d6, 0xa979f693, 0x212b9824, 0x51efe588, 0x41896797, 0xc14d8915, 0xce0b350c]
def m2v2B4ShaSt_6 : Array UInt32 := #[0x9673af3f, 0x86ef081d, 0xd708a119, 0x8dd6c934, 0x5fea5091, 0x6f3f5d94, 0xdad7b1ac, 0x4fa3e67a]
def m2v2B4ShaSt_7 : Array UInt32 := #[0x223507c5, 0xc53f7c68, 0xf8905bc7, 0x4dc22d19, 0xe1618118, 0x63e9dcba, 0x2043e70d, 0x34a31d3f]
def m2v2B4ShaSt_8 : Array UInt32 := #[0x0714da02, 0x3638d579, 0x7bfcd04c, 0x1b5748f2, 0x6156cefa, 0x8f6ddab7, 0xea0ca5a7, 0x67fccef5]
def m2v2B4ShaSt_9 : Array UInt32 := #[0xa76eae3c, 0xe215b403, 0x608a63c8, 0xf1ccadd8, 0x48166cc6, 0xfa0c4725, 0xba6ac40a, 0x7ecf42bd]
def m2v2B4ShaSt_10 : Array UInt32 := #[0xc1ca592f, 0x951044b4, 0x060c2692, 0x93642114, 0x163c05cf, 0xa98bd0f8, 0x082feda0, 0x280e2eff]
def m2v2B4ShaSt_11 : Array UInt32 := #[0x617d6197, 0xc379a7e1, 0x124ceef5, 0x219a4043, 0xb3a7a419, 0xb853fd9e, 0xd3991aef, 0xf263d218]
def m2v2B4ShaSt_12 : Array UInt32 := #[0x28bf4e7b, 0x0a225de2, 0xbe133304, 0xb7897cf2, 0x7de10297, 0x75cd40b1, 0x7ac90502, 0x2175d9f4]
def m2v2B4ShaSt_13 : Array UInt32 := #[0x30887473, 0xe82a7713, 0xa0f8cceb, 0x64aa3d8f, 0xb743b4ce, 0xb67f385b, 0x8f12fada, 0xd6356bab]
def m2v2B4ShaSt_14 : Array UInt32 := #[0xa5684b84, 0xd2d13a15, 0x5aac74a3, 0x253cd22b, 0x945b8b1f, 0x4008dc5a, 0xcb40d43b, 0x7d0478e2]
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_0 : m2v2B4BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_0 = m2v2B4ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_1 : m2v2B4BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_1 = m2v2B4ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_2 : m2v2B4BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_2 = m2v2B4ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_3 : m2v2B4BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_3 = m2v2B4ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_4 : m2v2B4BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_4 = m2v2B4ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_5 : m2v2B4BlkBatch_20.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_5 = m2v2B4ShaSt_6 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_6 : m2v2B4BlkBatch_24.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_6 = m2v2B4ShaSt_7 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_7 : m2v2B4BlkBatch_28.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_7 = m2v2B4ShaSt_8 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_8 : m2v2B4BlkBatch_32.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_8 = m2v2B4ShaSt_9 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_9 : m2v2B4BlkBatch_36.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_9 = m2v2B4ShaSt_10 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_10 : m2v2B4BlkBatch_40.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_10 = m2v2B4ShaSt_11 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_11 : m2v2B4BlkBatch_44.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_11 = m2v2B4ShaSt_12 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_12 : m2v2B4BlkBatch_48.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_12 = m2v2B4ShaSt_13 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B4ShaBatch_ok_13 : [m2v2B4PadBlk].foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_13 = m2v2B4ShaSt_14 := by decide
private theorem m2v2B4_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 16) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 39 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 16).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 16 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 17 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (16 + 1) = 17 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : (17 : Nat) ≤ 56 := by decide
  simp only [hle, ↓reduceIte, show (56 : Nat) - 17 = 39 by decide, Array.append_assoc]
private def m2v2B4ShaChunks : List (Array UInt8) := m2v2B4First52 ++ [m2v2B4PadBlk]
set_option maxRecDepth 40000 in
private theorem m2v2B4ShaChunks_len : ∀ c ∈ m2v2B4ShaChunks, c.size = 64 := by
  have hall : m2v2B4ShaChunks.all (fun c => c.size == 64) = true := by
    unfold m2v2B4ShaChunks m2v2B4First52; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 40000 in
private theorem m2v2B4First52_size : (flattenChunks m2v2B4First52).size = 3328 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 40000 in
private theorem m2v2B4Pad_eq : (m2v2B4Last16.push 0x80) ++ (List.replicate 39 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((3328 + 16).toUInt64 * 8)).toArray = m2v2B4PadBlk := by decide
private theorem m2v2B4ShaChunks_flat : flattenChunks m2v2B4ShaChunks = Sha256.padBytes whirM2V2_blob4.data := by
  change flattenChunks (m2v2B4First52 ++ [m2v2B4PadBlk]) = Sha256.padBytes (flattenChunks (m2v2B4First52 ++ [m2v2B4Last16]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  have hpre : (flattenChunks m2v2B4First52).size % 64 = 0 := by rw [m2v2B4First52_size]
  have hlast : m2v2B4Last16.size = 16 := by decide
  rw [m2v2B4_padBytes_append_last (flattenChunks m2v2B4First52) m2v2B4Last16 hpre hlast, m2v2B4First52_size, m2v2B4Pad_eq]
theorem whirM2V2_sha256_blob4 : Sha256.sha256 whirM2V2_blob4 = whirM2V2_blob4Hash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks whirM2V2_blob4.data m2v2B4ShaChunks m2v2B4ShaChunks_len m2v2B4ShaChunks_flat]
  have hfold : m2v2B4ShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = m2v2B4ShaSt_14 := by
    unfold m2v2B4ShaChunks m2v2B4First52
    change (m2v2B4BlkBatch_0 ++ m2v2B4BlkBatch_4 ++ m2v2B4BlkBatch_8 ++ m2v2B4BlkBatch_12 ++ m2v2B4BlkBatch_16 ++ m2v2B4BlkBatch_20 ++ m2v2B4BlkBatch_24 ++ m2v2B4BlkBatch_28 ++ m2v2B4BlkBatch_32 ++ m2v2B4BlkBatch_36 ++ m2v2B4BlkBatch_40 ++ m2v2B4BlkBatch_44 ++ m2v2B4BlkBatch_48 ++ [m2v2B4PadBlk]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B4ShaSt_0 = m2v2B4ShaSt_14
    simp only [List.foldl_append, m2v2B4ShaBatch_ok_0, m2v2B4ShaBatch_ok_1, m2v2B4ShaBatch_ok_2, m2v2B4ShaBatch_ok_3, m2v2B4ShaBatch_ok_4, m2v2B4ShaBatch_ok_5, m2v2B4ShaBatch_ok_6, m2v2B4ShaBatch_ok_7, m2v2B4ShaBatch_ok_8, m2v2B4ShaBatch_ok_9, m2v2B4ShaBatch_ok_10, m2v2B4ShaBatch_ok_11, m2v2B4ShaBatch_ok_12, m2v2B4ShaBatch_ok_13]
  dsimp only; rw [hfold]; decide
end CashVM.WhirM2Blake3V2Bytes
