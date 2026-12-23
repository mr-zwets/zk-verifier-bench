import CashVM.MiniVmV3Bytes
namespace CashVM.MiniVmV3Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
def mv3Blob1PadBlk : Array UInt8 := #[0xc0, 0x52, 0xa3, 0x01, 0x3c, 0x93, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x18, 0x38]
def mv3Blob1ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def mv3Blob1ShaSt_1 : Array UInt32 := #[0x8f646092, 0x77972a83, 0xa64e6916, 0x848ea247, 0x568f1b19, 0x6df40f4e, 0x5088f5c2, 0x0aff9f39]
def mv3Blob1ShaSt_2 : Array UInt32 := #[0x2b4561e0, 0xa4a72104, 0x5fa2eabe, 0x3f90a2c1, 0x608b3afb, 0x3bf2b582, 0x7ce9cf1c, 0x1315c51e]
def mv3Blob1ShaSt_3 : Array UInt32 := #[0x83506e66, 0x30f9c2d0, 0xda2c7124, 0x31b0157d, 0x919199b6, 0xe0db9f9c, 0x7486704b, 0x72852946]
def mv3Blob1ShaSt_4 : Array UInt32 := #[0x67a148a8, 0xe79c58a2, 0x8ba52f4f, 0x1e9144a9, 0xd38c3c67, 0xcd49df84, 0x45fd27a7, 0x242a3f43]
def mv3Blob1ShaSt_5 : Array UInt32 := #[0xc48481f3, 0x8fcf6cc5, 0x21d710f8, 0x2d409b53, 0x770df36e, 0x6c7cd619, 0xe8292bf1, 0x9aa8887f]
def mv3Blob1ShaSt_6 : Array UInt32 := #[0x56d969ef, 0x8307d7a0, 0xbf178f52, 0xd109f3ac, 0x01db2556, 0xf9617d51, 0x97133485, 0xadd5f48d]
def mv3Blob1ShaSt_7 : Array UInt32 := #[0xff8cca64, 0xc688fb3e, 0x9dba4522, 0x851b394e, 0x553b1d0e, 0x71c70e67, 0x1f6c1b42, 0x26a55114]
def mv3Blob1ShaSt_8 : Array UInt32 := #[0x9fdc77e0, 0x72fab9f3, 0xa436f025, 0xb37e1c85, 0x8509df3d, 0x5cabfe75, 0x4dcc0e9a, 0xe4b612a2]
def mv3Blob1ShaSt_9 : Array UInt32 := #[0xd7bedf70, 0x356267e6, 0x9ad8a889, 0x00653c36, 0x159d75fb, 0x2498a64a, 0x9b191ef6, 0x07b37fa4]
def mv3Blob1ShaSt_10 : Array UInt32 := #[0xfaf63cf9, 0x6bf1cee6, 0xf326449e, 0xc592e472, 0xde00b4a8, 0xf55cac35, 0x8a2a2fbb, 0xbcb54465]
def mv3Blob1ShaSt_11 : Array UInt32 := #[0xdb5dc609, 0x3835a911, 0x7c585f6d, 0x9258e4fd, 0x3d39b827, 0xfdc8f8d0, 0x91f2b073, 0x79e9fdde]
def mv3Blob1ShaSt_12 : Array UInt32 := #[0x653ee3fe, 0x846cffa9, 0x1a5ba1a6, 0x10c0756f, 0xeb168b31, 0xd34144c0, 0x9278803c, 0xfdad037f]
def mv3Blob1ShaSt_13 : Array UInt32 := #[0xc9271cea, 0x9579e0fc, 0x343a8fa3, 0x6fcd8708, 0x678e66b8, 0x34df448c, 0x4dbb9644, 0xcd4c8f0a]
def mv3Blob1ShaSt_14 : Array UInt32 := #[0x15058b31, 0x9df316fc, 0x5de54e8a, 0x98ff15b5, 0xec163e1c, 0x53427eae, 0x4e7817d7, 0xe5efb845]
def mv3Blob1ShaSt_15 : Array UInt32 := #[0x0ce0ffd1, 0x0a10b846, 0x9a3834e7, 0xd681ebec, 0xe6e22b1b, 0x994b9009, 0x667d19af, 0xa738866f]
def mv3Blob1ShaSt_16 : Array UInt32 := #[0x8c18632e, 0x7263f20d, 0xee41e7e7, 0xa7d3eea4, 0x162686b9, 0xee69d5a5, 0xe46d0a38, 0xbebdb04f]
def mv3Blob1ShaSt_17 : Array UInt32 := #[0x61515c87, 0x6e5de501, 0x5bbc3dba, 0x1bc2562c, 0x44ba4dbe, 0x5a79cbee, 0x846b266b, 0xd478c41d]
def mv3Blob1ShaSt_18 : Array UInt32 := #[0x21f1f45e, 0xf49bdd85, 0xf33dad82, 0xbc250547, 0xb89c1366, 0x3561594d, 0x035239b8, 0xed5da8db]
def mv3Blob1ShaSt_19 : Array UInt32 := #[0xceec4dd9, 0x4ca8590a, 0xc411cc66, 0x8fa15793, 0xb3a4a167, 0xec7f0fd2, 0x77256c4d, 0x958a8461]
def mv3Blob1ShaSt_20 : Array UInt32 := #[0x7c954680, 0x84b6ac44, 0x01681499, 0x89c2f644, 0x2098ff31, 0x75949d71, 0xb8d1f4dc, 0xa5a9ebb4]
def mv3Blob1ShaSt_21 : Array UInt32 := #[0x39e716c6, 0xfb86ce4d, 0x3203a53d, 0x7e3cae7c, 0x4fa9824f, 0xd4a58ab7, 0x2e32af24, 0x969d7fad]
def mv3Blob1ShaSt_22 : Array UInt32 := #[0xbddd345a, 0x27727898, 0x2e757ffb, 0x0dbd07f4, 0xc90fbd29, 0x20c6fa1e, 0x40016987, 0x5ed5ed1d]
def mv3Blob1ShaSt_23 : Array UInt32 := #[0x98481733, 0x3ab84f4c, 0xd94fa4e7, 0x5495b08d, 0xa01e5bc2, 0x47c6cf4c, 0x0c27f750, 0x0360a8ae]
def mv3Blob1ShaSt_24 : Array UInt32 := #[0xb4f806cd, 0x69308fa5, 0xe9a2588e, 0x97f6c8e7, 0x72aa559c, 0xf6aeef46, 0x72c6adaf, 0xc8c5ac60]
def mv3Blob1ShaSt_25 : Array UInt32 := #[0x4e19b14b, 0xd364488a, 0xd0bd50ce, 0xf916e713, 0xbf63cf3f, 0x98f3d462, 0x546eb685, 0x52d6f509]
def mv3Blob1ShaSt_26 : Array UInt32 := #[0x02f6b4d3, 0x59b37232, 0x3576c310, 0xf4577cba, 0x5fd0a2e9, 0xd43c885e, 0x787e1036, 0x169f1004]
def mv3Blob1ShaSt_27 : Array UInt32 := #[0x05ee0f01, 0x786e7964, 0x1b0af443, 0x8ce63e43, 0x9cc24158, 0xaa6717a1, 0x498be960, 0x8385fd0e]
def mv3Blob1ShaSt_28 : Array UInt32 := #[0xe597ab17, 0x1f71e407, 0x72ab3a11, 0xa89bcfbf, 0x83fa26cc, 0x78cca896, 0x1d618842, 0x60b8ccb4]
def mv3Blob1ShaSt_29 : Array UInt32 := #[0xf3d58104, 0xfda2f089, 0x07c2c720, 0x39c82d80, 0xa92525aa, 0x4ef3d314, 0xe15323a9, 0x65189925]
def mv3Blob1ShaSt_30 : Array UInt32 := #[0x73d47aa5, 0x9a9eb09b, 0x967cfd4a, 0x742cba69, 0x6e64c32d, 0x8ba6148f, 0x51558045, 0x7da669be]
def mv3Blob1ShaSt_31 : Array UInt32 := #[0xdde5d007, 0x1946a9da, 0xd718bca9, 0x4be45f5d, 0xa982a246, 0x38722232, 0xb8951cdf, 0xccfa519a]
def mv3Blob1ShaSt_32 : Array UInt32 := #[0x8cefb12f, 0xfc7c242e, 0xee831290, 0x37513333, 0x224b6ad8, 0xe7faf395, 0x51cb1eda, 0x5d3443a6]
def mv3Blob1ShaSt_33 : Array UInt32 := #[0xf6613af4, 0x74d9d9fc, 0x2256ec1a, 0x8a4942a6, 0xd970579c, 0x9c2cc405, 0xb0491d61, 0xf5ddfef8]
def mv3Blob1ShaSt_34 : Array UInt32 := #[0xdfb4112e, 0x3616f7ad, 0x755652d4, 0xa68c752e, 0x63cd46d9, 0xbcdb122c, 0x6643944a, 0x6f290ec9]
def mv3Blob1ShaSt_35 : Array UInt32 := #[0xb497fc4c, 0x88581591, 0x486ad814, 0xa69a7c44, 0x09932b2f, 0x89e6219b, 0xfa81dee7, 0xb00c451a]
def mv3Blob1ShaSt_36 : Array UInt32 := #[0x98c5ae71, 0x4623fb3d, 0x7a316f04, 0x1ee97471, 0xbeb8ccfa, 0xc8a5f95a, 0xbcb2a49e, 0xf48bb444]
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_0 : mv3Blob1BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_0 = mv3Blob1ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_1 : mv3Blob1BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_1 = mv3Blob1ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_2 : mv3Blob1BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_2 = mv3Blob1ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_3 : mv3Blob1BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_3 = mv3Blob1ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_4 : mv3Blob1BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_4 = mv3Blob1ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_5 : mv3Blob1BlkBatch_20.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_5 = mv3Blob1ShaSt_6 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_6 : mv3Blob1BlkBatch_24.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_6 = mv3Blob1ShaSt_7 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_7 : mv3Blob1BlkBatch_28.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_7 = mv3Blob1ShaSt_8 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_8 : mv3Blob1BlkBatch_32.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_8 = mv3Blob1ShaSt_9 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_9 : mv3Blob1BlkBatch_36.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_9 = mv3Blob1ShaSt_10 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_10 : mv3Blob1BlkBatch_40.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_10 = mv3Blob1ShaSt_11 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_11 : mv3Blob1BlkBatch_44.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_11 = mv3Blob1ShaSt_12 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_12 : mv3Blob1BlkBatch_48.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_12 = mv3Blob1ShaSt_13 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_13 : mv3Blob1BlkBatch_52.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_13 = mv3Blob1ShaSt_14 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_14 : mv3Blob1BlkBatch_56.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_14 = mv3Blob1ShaSt_15 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_15 : mv3Blob1BlkBatch_60.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_15 = mv3Blob1ShaSt_16 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_16 : mv3Blob1BlkBatch_64.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_16 = mv3Blob1ShaSt_17 := by decide
set_option maxRecDepth 200000 in
theorem mv3Blob1ShaBatch_ok_17 : mv3Blob1BlkBatch_68.foldl (fun acc blk => Sha256.compressBlock acc blk 0) mv3Blob1ShaSt_17 = mv3Blob1ShaSt_18 := by decide
end CashVM.MiniVmV3Bytes
