import CashVM.WhirM2Blake3V2Bytes
namespace CashVM.WhirM2Blake3V2Bytes
open CashVM CashVM.WhirD13Bytes CashVM.Plonky3D28Bytes
def m2v2B1PadBlk : Array UInt8 := #[0x01, 0x39, 0x67, 0x01, 0x3a, 0x68, 0x68, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x16, 0x40]
def m2v2B1ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def m2v2B1ShaSt_1 : Array UInt32 := #[0x10b6ee37, 0x359d203b, 0x7e6bb4b8, 0x0664a0bc, 0xac098f3c, 0xb0b53fad, 0x903157d1, 0x96621d93]
def m2v2B1ShaSt_2 : Array UInt32 := #[0x36f67e36, 0x3cf6f292, 0x4b8bbdb3, 0x7546f408, 0xa40d5e61, 0xb2c741dd, 0xfa95543c, 0x96542e0a]
def m2v2B1ShaSt_3 : Array UInt32 := #[0xe9d48a42, 0xdcf96348, 0x312336e0, 0x202520aa, 0x7772948e, 0x122711e9, 0xe1b802bc, 0xcc01e064]
def m2v2B1ShaSt_4 : Array UInt32 := #[0xa0aba6a0, 0x97af2a94, 0xfc45383c, 0x37e2353a, 0xb05231f5, 0xd5d9ebe9, 0x5d1b45bb, 0x32f1e497]
def m2v2B1ShaSt_5 : Array UInt32 := #[0xa640ccea, 0x1993a5a3, 0x64721ddf, 0xc43cc359, 0x34f714a7, 0xe6f0d127, 0x5f5e6c35, 0xd7a01bda]
def m2v2B1ShaSt_6 : Array UInt32 := #[0x24cb86b2, 0x4a66b429, 0xbca1a15b, 0xb560affa, 0x0dda4443, 0xfdcdc898, 0x5eb450cc, 0x00672944]
def m2v2B1ShaSt_7 : Array UInt32 := #[0xda4dc513, 0xcf1895f6, 0xc99a63f4, 0x4166cfbf, 0xcbf6379b, 0x705060df, 0x388ed3fe, 0x0de0f0d9]
def m2v2B1ShaSt_8 : Array UInt32 := #[0xe632ada0, 0xa6d08b10, 0x85075bdf, 0x6538bc0f, 0xf9cad698, 0x7c33389d, 0xcaa16f5e, 0x07902bce]
def m2v2B1ShaSt_9 : Array UInt32 := #[0x52cff59b, 0x4f296749, 0x827bace0, 0x5866438b, 0x59bb9795, 0x8c91f40d, 0xc2ed1331, 0xed7df563]
def m2v2B1ShaSt_10 : Array UInt32 := #[0xacfa7648, 0x152682e2, 0x7a75f20f, 0x894d4b7e, 0x7fba2d2d, 0x2662e9cb, 0xdbce9f2d, 0x8a017f52]
def m2v2B1ShaSt_11 : Array UInt32 := #[0xe77c3680, 0x63696a3b, 0xbb982ac8, 0x3e8a7ebc, 0x19098586, 0xcb2deb47, 0xf8e091b4, 0x76450837]
def m2v2B1ShaSt_12 : Array UInt32 := #[0xf6845d51, 0xbdf86608, 0x770b7968, 0xe7eddadc, 0x22a23ac6, 0xf65d750c, 0xed5a7f9f, 0xd8ea0224]
def m2v2B1ShaSt_13 : Array UInt32 := #[0x7b0713b6, 0xca078374, 0x11d2c5f1, 0xfecd58ea, 0x4ca9b1aa, 0x60cff273, 0x30aa66e9, 0x56110dd5]
def m2v2B1ShaSt_14 : Array UInt32 := #[0xd780a318, 0x9dacac2f, 0xd62d86fd, 0x18b15eb3, 0xd9779a42, 0x7149e97f, 0x5ba6b3f9, 0x43ee6663]
def m2v2B1ShaSt_15 : Array UInt32 := #[0x1c89d1a5, 0x05fc46ad, 0x3e7b046b, 0x4a2b3db3, 0xc68f5980, 0x0e350912, 0xc67b828c, 0xc29da60b]
def m2v2B1ShaSt_16 : Array UInt32 := #[0xbba07773, 0x670c6d99, 0xc73b0f89, 0xa559b028, 0xb8b6f25f, 0x9d184cd7, 0x43fefa3d, 0xd4f4c048]
def m2v2B1ShaSt_17 : Array UInt32 := #[0xe94c8e31, 0xbd575498, 0x718ff5ff, 0x9e9e88a5, 0x8ea29ed9, 0x70b37dbf, 0xad0694a8, 0x671cda66]
def m2v2B1ShaSt_18 : Array UInt32 := #[0xcf360165, 0x79de0d29, 0xf3e06702, 0x7ae1d7df, 0x31df8c96, 0x673a549f, 0x1957e6bd, 0x8e5c36cd]
def m2v2B1ShaSt_19 : Array UInt32 := #[0xd9c9634a, 0xec5d4a2e, 0x39b630af, 0xd94b3aeb, 0x74234bf5, 0xb835a62e, 0xcaf83e4a, 0x996db121]
def m2v2B1ShaSt_20 : Array UInt32 := #[0xefefebfb, 0xf4e985a0, 0xa5f4710a, 0xccc9eff1, 0xc40d2755, 0xe12c82b8, 0x3ddb5cd3, 0x4843a919]
def m2v2B1ShaSt_21 : Array UInt32 := #[0xc0181635, 0x68565d8b, 0xcce4dd27, 0x240c047c, 0x29d53ba3, 0xdd4ee18b, 0xd321c518, 0xcb0e1b44]
def m2v2B1ShaSt_22 : Array UInt32 := #[0x69997d1a, 0xa9b00347, 0x93bcec08, 0xf0359576, 0x92faa4c6, 0xf2c6f44e, 0xc7861fa1, 0xc86076e4]
def m2v2B1ShaSt_23 : Array UInt32 := #[0x5013a5c2, 0xc3c0c80b, 0x28b13493, 0x727394c2, 0xf7946000, 0x2c6adb9e, 0x7b7f0568, 0xe9eb5d5b]
def m2v2B1ShaSt_24 : Array UInt32 := #[0x1498c7b2, 0xb539e840, 0xdcb3ea3b, 0x172ff791, 0xb3485d60, 0x6617fac8, 0x383e8e09, 0xe525b080]
def m2v2B1ShaSt_25 : Array UInt32 := #[0x4b1438a9, 0xe77cce6c, 0x17bb1236, 0x9b8be88a, 0x26de685b, 0x7889df87, 0x2ace7720, 0x4d34ac5b]
def m2v2B1ShaSt_26 : Array UInt32 := #[0x4e908c06, 0x55775b62, 0x0cf0108d, 0xbed4606c, 0x0260db14, 0x04f7b988, 0x33ce7112, 0x3e41d00b]
def m2v2B1ShaSt_27 : Array UInt32 := #[0x81875885, 0xe80f0708, 0x52245a8b, 0x17f89a11, 0x5af60ee1, 0xe9772bc5, 0x2ec0c42e, 0x57e9f3aa]
def m2v2B1ShaSt_28 : Array UInt32 := #[0xc4f091d4, 0x44960dea, 0xc4a5a9b3, 0x1b07aff5, 0xc8426d86, 0xde1f33c7, 0x38371844, 0x96a336ec]
def m2v2B1ShaSt_29 : Array UInt32 := #[0x8ca3c2db, 0x8d2da7a8, 0x1fd3f365, 0x13493107, 0x890b5fc4, 0x0a5508ce, 0xb6b49ca3, 0xcd1570b5]
def m2v2B1ShaSt_30 : Array UInt32 := #[0x56b17f82, 0xdcb6ea4a, 0xadcf5bdc, 0x5ecad3fe, 0xca81d606, 0xe9d42079, 0x612ed4fe, 0x25afc3bf]
def m2v2B1ShaSt_31 : Array UInt32 := #[0x5c1b6ff2, 0xc78b607a, 0x8b6dc001, 0x3ec2ec98, 0x13c48343, 0xa0469c5d, 0x3792a26b, 0xe162c742]
def m2v2B1ShaSt_32 : Array UInt32 := #[0x546833a9, 0x77f39c18, 0x9cd86ca7, 0x87029f0c, 0xaa888098, 0xdcb2d61a, 0xf9ea7eb7, 0x0a29531a]
def m2v2B1ShaSt_33 : Array UInt32 := #[0xb148e5d6, 0xcbad645f, 0x8ec69687, 0x7a2389d7, 0x122c1547, 0xe9c2c613, 0x2d8bb283, 0x34d5424c]
def m2v2B1ShaSt_34 : Array UInt32 := #[0x80079c54, 0xc5ed3035, 0x473ff913, 0xdb6b6eb9, 0x9370c1b1, 0x9a9c651f, 0x15b72cc6, 0x2c348005]
def m2v2B1ShaSt_35 : Array UInt32 := #[0xebb57f23, 0xade9bae3, 0x27e1d8d9, 0x0f3df0c0, 0x816f9c08, 0x324e8a58, 0x94f68919, 0x01f57068]
def m2v2B1ShaSt_36 : Array UInt32 := #[0x9973ae1f, 0x04bbedeb, 0x31e41fea, 0x1cd2afcd, 0x3af2089c, 0x234c2bbd, 0x53926684, 0xb22d5045]
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_0 : m2v2B1BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_0 = m2v2B1ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_1 : m2v2B1BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_1 = m2v2B1ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_2 : m2v2B1BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_2 = m2v2B1ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_3 : m2v2B1BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_3 = m2v2B1ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_4 : m2v2B1BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_4 = m2v2B1ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_5 : m2v2B1BlkBatch_20.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_5 = m2v2B1ShaSt_6 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_6 : m2v2B1BlkBatch_24.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_6 = m2v2B1ShaSt_7 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_7 : m2v2B1BlkBatch_28.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_7 = m2v2B1ShaSt_8 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_8 : m2v2B1BlkBatch_32.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_8 = m2v2B1ShaSt_9 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_9 : m2v2B1BlkBatch_36.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_9 = m2v2B1ShaSt_10 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_10 : m2v2B1BlkBatch_40.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_10 = m2v2B1ShaSt_11 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_11 : m2v2B1BlkBatch_44.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_11 = m2v2B1ShaSt_12 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_12 : m2v2B1BlkBatch_48.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_12 = m2v2B1ShaSt_13 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_13 : m2v2B1BlkBatch_52.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_13 = m2v2B1ShaSt_14 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_14 : m2v2B1BlkBatch_56.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_14 = m2v2B1ShaSt_15 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_15 : m2v2B1BlkBatch_60.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_15 = m2v2B1ShaSt_16 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_16 : m2v2B1BlkBatch_64.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_16 = m2v2B1ShaSt_17 := by decide
set_option maxRecDepth 200000 in
theorem m2v2B1ShaBatch_ok_17 : m2v2B1BlkBatch_68.foldl (fun acc blk => Sha256.compressBlock acc blk 0) m2v2B1ShaSt_17 = m2v2B1ShaSt_18 := by decide
end CashVM.WhirM2Blake3V2Bytes
