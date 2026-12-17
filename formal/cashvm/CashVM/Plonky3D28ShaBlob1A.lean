import CashVM.Plonky3D28Bytes
namespace CashVM.Plonky3D28Bytes
open CashVM CashVM.WhirD13Bytes
def p3Blob1PadBlk0 : Array UInt8 := #[0x52, 0x79, 0x54, 0x89, 0x06, 0x5a, 0x7a, 0x5a, 0x7a, 0x5a, 0x7a, 0x5f, 0x89, 0x04, 0x6b, 0x51, 0x8a, 0x6c, 0x01, 0x6b, 0x89, 0x04, 0x54, 0x8a, 0x51, 0x8a, 0x55, 0x89, 0x03, 0x01, 0x23, 0x8a, 0x59, 0x89, 0x58, 0xc3, 0x9d, 0xc0, 0xc7, 0x57, 0x65, 0x76, 0xc7, 0x52, 0x79, 0x88, 0x8c, 0x76, 0x00, 0x9f, 0x66, 0x6d, 0xc0, 0x02, 0xe8, 0x03, 0x93, 0x8a, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00]
def p3Blob1PadBlk1 : Array UInt8 := #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfd, 0xd0]
def p3Blob1ShaSt_0 : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def p3Blob1ShaSt_1 : Array UInt32 := #[0xa30a22c3, 0xc4c32359, 0x44134648, 0x0db5bf3d, 0xca0dccb6, 0xa0aa03a7, 0x90ca9313, 0x8e8655e2]
def p3Blob1ShaSt_2 : Array UInt32 := #[0x3f46df07, 0x956e54b2, 0xdbb5c774, 0x29c3cf79, 0xacb71a68, 0xb3678bcc, 0xdf8c0738, 0x725e6524]
def p3Blob1ShaSt_3 : Array UInt32 := #[0x35ef399b, 0xc66958e2, 0x09fb51c7, 0x09421eca, 0xb4ae97a4, 0xedd52403, 0x4de9169c, 0x23b0ebe0]
def p3Blob1ShaSt_4 : Array UInt32 := #[0x079b741a, 0xfb72b865, 0x69090aa7, 0xc455a47f, 0xfa975f54, 0x33e51df8, 0xc4e1e2de, 0x04edde30]
def p3Blob1ShaSt_5 : Array UInt32 := #[0x2c30ff7c, 0xe3f119e5, 0x3bb5e354, 0x5902f0ec, 0x5cd7f8a5, 0x691e4e2a, 0xb387cc2a, 0x49057770]
def p3Blob1ShaSt_6 : Array UInt32 := #[0x285aa05c, 0x4185b2b0, 0x1271c478, 0xe9b74621, 0xc63ea2d2, 0x6c87fdb7, 0x5ce8c408, 0x754c6b25]
def p3Blob1ShaSt_7 : Array UInt32 := #[0x292c71a9, 0xce91413d, 0x5bd5629a, 0x0009a14f, 0x99470b44, 0xe7dd1786, 0x1423f846, 0x5d4cd930]
def p3Blob1ShaSt_8 : Array UInt32 := #[0x2b8b3ae3, 0x020e99e5, 0x8fc89f45, 0x1632119b, 0xe16984a5, 0x3aa13cbc, 0x04dcc6cf, 0x480dba74]
def p3Blob1ShaSt_9 : Array UInt32 := #[0x39337dee, 0x33f7a246, 0x43671ea6, 0xa57c8dd9, 0x32431fc4, 0x3443d736, 0xe47b1619, 0x164efb21]
def p3Blob1ShaSt_10 : Array UInt32 := #[0x27f0de1f, 0x6e1d979b, 0xc8bf85b7, 0xd75aecae, 0x22d346b9, 0xa5755724, 0x2e4b9185, 0xa235c480]
def p3Blob1ShaSt_11 : Array UInt32 := #[0xfaf66f8d, 0xeb6c0b42, 0x9dcdae1f, 0xa3bdf359, 0x11c0727f, 0xefd3d1be, 0xad75829b, 0x026d1776]
def p3Blob1ShaSt_12 : Array UInt32 := #[0x6b3bc4d8, 0xddd5922f, 0x716cd3c8, 0xa67ca11f, 0x69b22d99, 0x1fd3f603, 0xa6e49a37, 0x1f8ff4e1]
def p3Blob1ShaSt_13 : Array UInt32 := #[0x2aee0cdb, 0x9829987d, 0x36cec064, 0xad83ba43, 0x416ef7d5, 0x5b314862, 0x6711c255, 0x15a71e6a]
def p3Blob1ShaSt_14 : Array UInt32 := #[0xc605aad3, 0xd2aa8706, 0x41b6ea2d, 0xc18ca0c8, 0x46af6d1f, 0x54d24335, 0x7fcc9ec0, 0x7cb34858]
def p3Blob1ShaSt_15 : Array UInt32 := #[0x758da129, 0xfdaaea38, 0xa72d1a63, 0x37209503, 0xdd804d1b, 0xcf4105e4, 0x034407f8, 0x234f2e03]
def p3Blob1ShaSt_16 : Array UInt32 := #[0x390fbd82, 0x681f40a7, 0x650e73d4, 0x3d692030, 0xa5fa21e2, 0xa2de1f75, 0x3b73dd00, 0x917b4f84]
def p3Blob1ShaSt_17 : Array UInt32 := #[0x9f90e33c, 0x5d31abde, 0x98bd78b9, 0x5db003c4, 0xbaffc7ee, 0x4c42f1bf, 0xa9d88b8a, 0xfa52b20b]
def p3Blob1ShaSt_18 : Array UInt32 := #[0x824dbd16, 0xf49ee4d8, 0x9f358619, 0xad5520d9, 0x0b962c8b, 0x0189e764, 0xc2dc0685, 0x3b6ba6c2]
def p3Blob1ShaSt_19 : Array UInt32 := #[0xe25cf922, 0xb7eecc36, 0xca1725f3, 0xe6e87687, 0xb9728cb1, 0xa2bd8977, 0x1711ed79, 0x22950629]
def p3Blob1ShaSt_20 : Array UInt32 := #[0xe1891c05, 0x7921e301, 0xd67bbc44, 0xe43ef599, 0x0eac8b80, 0x6df1c1ed, 0x84315c92, 0x5ce49e3e]
def p3Blob1ShaSt_21 : Array UInt32 := #[0x6c938692, 0x85af6bae, 0xa11138b0, 0x57ab8ab0, 0xfeb511e6, 0xdc23a721, 0xeb335c7a, 0xc75fd770]
def p3Blob1ShaSt_22 : Array UInt32 := #[0x5c2434db, 0x5a382a73, 0xef721813, 0x53f56c1f, 0x743e3d23, 0x28b01331, 0x18d5dca7, 0x69fb6316]
def p3Blob1ShaSt_23 : Array UInt32 := #[0xc33888d5, 0x12c877d8, 0xe5fd5f94, 0x22183aa9, 0x79307810, 0x24632003, 0x7b0e0f44, 0xc96068d5]
def p3Blob1ShaSt_24 : Array UInt32 := #[0x1b7013d1, 0xa841a4bd, 0x354873b7, 0x43f3055d, 0x500e6a77, 0x8c0e67b6, 0x98c65776, 0xd7277a40]
def p3Blob1ShaSt_25 : Array UInt32 := #[0x5a77bf5c, 0xbe8ff964, 0xce3410d9, 0x76a3288f, 0x26bdccb8, 0x66c5bd60, 0xc0e221bb, 0x433bf92f]
def p3Blob1ShaSt_26 : Array UInt32 := #[0x781eb1b8, 0x91000bfc, 0xa22e5fc6, 0x09fd9900, 0x447e81db, 0xdc7e826e, 0xfcfe6577, 0x4b1d1bd8]
def p3Blob1ShaSt_27 : Array UInt32 := #[0xa350435e, 0x838ce406, 0xf4181557, 0xd2ba215a, 0xe4b85f22, 0x3eb20bcd, 0x38312849, 0x6d3b3206]
def p3Blob1ShaSt_28 : Array UInt32 := #[0x5db11ca2, 0x636da791, 0x941f6180, 0xca3819e4, 0x282e4e49, 0x36a4e018, 0x88df13ae, 0x80251a89]
def p3Blob1ShaSt_29 : Array UInt32 := #[0xad7af8b5, 0xe59bd992, 0x94e691c1, 0x10683f68, 0x04c8d9b1, 0x589e8db1, 0x787062eb, 0xdde20d62]
def p3Blob1ShaSt_30 : Array UInt32 := #[0xe569d47b, 0x4f29f047, 0xe2d0ee1e, 0x5fba470f, 0x1e33038b, 0xee6eef35, 0x3f01bffc, 0x0db08fd5]
def p3Blob1ShaSt_31 : Array UInt32 := #[0xc704160e, 0x6c002421, 0xcd98c42a, 0x8f492f72, 0x6f4f4330, 0x1852bf8d, 0x40a58271, 0x8ad43fbf]
def p3Blob1ShaSt_32 : Array UInt32 := #[0xac1e42d3, 0xe1ddf76e, 0x532823ae, 0x5100a702, 0xf0a16988, 0x124cd1ac, 0x9d002400, 0xd624bb0d]
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_0 : p3Blob1BlkBatch_0.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_0 = p3Blob1ShaSt_1 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_1 : p3Blob1BlkBatch_4.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_1 = p3Blob1ShaSt_2 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_2 : p3Blob1BlkBatch_8.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_2 = p3Blob1ShaSt_3 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_3 : p3Blob1BlkBatch_12.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_3 = p3Blob1ShaSt_4 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_4 : p3Blob1BlkBatch_16.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_4 = p3Blob1ShaSt_5 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_5 : p3Blob1BlkBatch_20.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_5 = p3Blob1ShaSt_6 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_6 : p3Blob1BlkBatch_24.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_6 = p3Blob1ShaSt_7 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_7 : p3Blob1BlkBatch_28.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_7 = p3Blob1ShaSt_8 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_8 : p3Blob1BlkBatch_32.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_8 = p3Blob1ShaSt_9 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_9 : p3Blob1BlkBatch_36.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_9 = p3Blob1ShaSt_10 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_10 : p3Blob1BlkBatch_40.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_10 = p3Blob1ShaSt_11 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_11 : p3Blob1BlkBatch_44.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_11 = p3Blob1ShaSt_12 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_12 : p3Blob1BlkBatch_48.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_12 = p3Blob1ShaSt_13 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_13 : p3Blob1BlkBatch_52.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_13 = p3Blob1ShaSt_14 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_14 : p3Blob1BlkBatch_56.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_14 = p3Blob1ShaSt_15 := by decide
set_option maxRecDepth 200000 in
theorem p3Blob1ShaBatch_ok_15 : p3Blob1BlkBatch_60.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3Blob1ShaSt_15 = p3Blob1ShaSt_16 := by decide
end CashVM.Plonky3D28Bytes
