import CashVM.Plonky3D28ShaPrefA
namespace CashVM.Plonky3D28Bytes
open CashVM CashVM.WhirD13Bytes
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_16 : p3PrefBlkBatch_64.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_16 = p3PrefShaSt_17 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_17 : p3PrefBlkBatch_68.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_17 = p3PrefShaSt_18 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_18 : p3PrefBlkBatch_72.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_18 = p3PrefShaSt_19 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_19 : p3PrefBlkBatch_76.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_19 = p3PrefShaSt_20 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_20 : p3PrefBlkBatch_80.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_20 = p3PrefShaSt_21 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_21 : p3PrefBlkBatch_84.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_21 = p3PrefShaSt_22 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_22 : p3PrefBlkBatch_88.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_22 = p3PrefShaSt_23 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_23 : p3PrefBlkBatch_92.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_23 = p3PrefShaSt_24 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_24 : p3PrefBlkBatch_96.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_24 = p3PrefShaSt_25 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_25 : p3PrefBlkBatch_100.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_25 = p3PrefShaSt_26 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_26 : p3PrefBlkBatch_104.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_26 = p3PrefShaSt_27 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_27 : p3PrefBlkBatch_108.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_27 = p3PrefShaSt_28 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_28 : p3PrefBlkBatch_112.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_28 = p3PrefShaSt_29 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_29 : p3PrefBlkBatch_116.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_29 = p3PrefShaSt_30 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_30 : p3PrefBlkBatch_120.foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_30 = p3PrefShaSt_31 := by decide
set_option maxRecDepth 200000 in
theorem p3PrefShaBatch_ok_31 : [p3PrefBlk_124, p3PrefBlk_125, p3PrefPadBlk0, p3PrefPadBlk1].foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_31 = p3PrefShaSt_32 := by decide
private theorem p3Pref_padBytes_append_last (pre last : Array UInt8) (hpre : pre.size % 64 = 0) (hlast : last.size = 61) :
    Sha256.padBytes (pre ++ last) = pre ++ ((last.push 0x80) ++ (List.replicate 58 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((pre.size + 61).toUInt64 * 8)).toArray) := by
  unfold Sha256.padBytes; dsimp only
  have hsz : (pre ++ last).size = pre.size + 61 := by rw [Array.size_append, hlast]
  have hpush : (pre ++ last).push 0x80 = pre ++ last.push 0x80 := by cases pre; cases last; simp [Array.push, List.append_assoc]
  rw [hsz, hpush]
  have hrem : (pre ++ last.push 0x80).size % 64 = 62 := by
    rw [Array.size_append, Array.size_push, hlast]
    have : pre.size + (61 + 1) = 62 + 64 * (pre.size / 64) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hrem]
  have hle : ¬ ((62 : Nat) ≤ 56) := by decide
  simp only [hle, ↓reduceIte, Array.append_assoc]
private def p3PrefRem_0 : List UInt8 := []
private def p3PrefRem_1 : List UInt8 := [0xca, 0xcd, 0x04]
private def p3PrefRem_2 : List UInt8 := [0x24, 0x7a, 0x75]
private def p3PrefRem_3 : List UInt8 := [0x13, 0x6c, 0x03]
private def p3PrefRem_4 : List UInt8 := [0x19, 0x71, 0x33]
private def p3PrefRem_5 : List UInt8 := [0x51, 0x53, 0x8a]
private def p3PrefRem_6 : List UInt8 := [0x71, 0x16, 0x68]
private def p3PrefRem_7 : List UInt8 := [0x95, 0x09, 0x01]
private def p3PrefRem_8 : List UInt8 := [0x80, 0x7e, 0x25]
private def p3PrefRem_9 : List UInt8 := [0x66, 0x75, 0x01]
private def p3PrefRem_10 : List UInt8 := [0x79, 0x58, 0x79]
private def p3PrefRem_11 : List UInt8 := [0x63, 0x00, 0x01]
private def p3PrefRem_12 : List UInt8 := [0x93, 0x09, 0x01]
private def p3PrefRem_13 : List UInt8 := [0x20, 0x01, 0x8d]
private def p3PrefRem_14 : List UInt8 := [0x7a, 0x56, 0x7a]
private def p3PrefRem_15 : List UInt8 := [0x01, 0x15, 0x89]
private def p3PrefSrc_0 : List (List UInt8) := [[0x4d, 0xba, 0x1f], p3Blob1Blk_0.toList, p3Blob1Blk_1.toList, p3Blob1Blk_2.toList, p3Blob1Blk_3.toList, p3Blob1Blk_4.toList, p3Blob1Blk_5.toList, p3Blob1Blk_6.toList, p3Blob1Blk_7.toList]
private def p3PrefDst_0 : List (List UInt8) := [p3PrefBlk_0.toList, p3PrefBlk_1.toList, p3PrefBlk_2.toList, p3PrefBlk_3.toList, p3PrefBlk_4.toList, p3PrefBlk_5.toList, p3PrefBlk_6.toList, p3PrefBlk_7.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_0 : p3PrefRem_0 ++ p3PrefSrc_0.flatten = p3PrefDst_0.flatten ++ p3PrefRem_1 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_1 : List (List UInt8) := [p3Blob1Blk_8.toList, p3Blob1Blk_9.toList, p3Blob1Blk_10.toList, p3Blob1Blk_11.toList, p3Blob1Blk_12.toList, p3Blob1Blk_13.toList, p3Blob1Blk_14.toList, p3Blob1Blk_15.toList]
private def p3PrefDst_1 : List (List UInt8) := [p3PrefBlk_8.toList, p3PrefBlk_9.toList, p3PrefBlk_10.toList, p3PrefBlk_11.toList, p3PrefBlk_12.toList, p3PrefBlk_13.toList, p3PrefBlk_14.toList, p3PrefBlk_15.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_1 : p3PrefRem_1 ++ p3PrefSrc_1.flatten = p3PrefDst_1.flatten ++ p3PrefRem_2 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_2 : List (List UInt8) := [p3Blob1Blk_16.toList, p3Blob1Blk_17.toList, p3Blob1Blk_18.toList, p3Blob1Blk_19.toList, p3Blob1Blk_20.toList, p3Blob1Blk_21.toList, p3Blob1Blk_22.toList, p3Blob1Blk_23.toList]
private def p3PrefDst_2 : List (List UInt8) := [p3PrefBlk_16.toList, p3PrefBlk_17.toList, p3PrefBlk_18.toList, p3PrefBlk_19.toList, p3PrefBlk_20.toList, p3PrefBlk_21.toList, p3PrefBlk_22.toList, p3PrefBlk_23.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_2 : p3PrefRem_2 ++ p3PrefSrc_2.flatten = p3PrefDst_2.flatten ++ p3PrefRem_3 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_3 : List (List UInt8) := [p3Blob1Blk_24.toList, p3Blob1Blk_25.toList, p3Blob1Blk_26.toList, p3Blob1Blk_27.toList, p3Blob1Blk_28.toList, p3Blob1Blk_29.toList, p3Blob1Blk_30.toList, p3Blob1Blk_31.toList]
private def p3PrefDst_3 : List (List UInt8) := [p3PrefBlk_24.toList, p3PrefBlk_25.toList, p3PrefBlk_26.toList, p3PrefBlk_27.toList, p3PrefBlk_28.toList, p3PrefBlk_29.toList, p3PrefBlk_30.toList, p3PrefBlk_31.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_3 : p3PrefRem_3 ++ p3PrefSrc_3.flatten = p3PrefDst_3.flatten ++ p3PrefRem_4 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_4 : List (List UInt8) := [p3Blob1Blk_32.toList, p3Blob1Blk_33.toList, p3Blob1Blk_34.toList, p3Blob1Blk_35.toList, p3Blob1Blk_36.toList, p3Blob1Blk_37.toList, p3Blob1Blk_38.toList, p3Blob1Blk_39.toList]
private def p3PrefDst_4 : List (List UInt8) := [p3PrefBlk_32.toList, p3PrefBlk_33.toList, p3PrefBlk_34.toList, p3PrefBlk_35.toList, p3PrefBlk_36.toList, p3PrefBlk_37.toList, p3PrefBlk_38.toList, p3PrefBlk_39.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_4 : p3PrefRem_4 ++ p3PrefSrc_4.flatten = p3PrefDst_4.flatten ++ p3PrefRem_5 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_5 : List (List UInt8) := [p3Blob1Blk_40.toList, p3Blob1Blk_41.toList, p3Blob1Blk_42.toList, p3Blob1Blk_43.toList, p3Blob1Blk_44.toList, p3Blob1Blk_45.toList, p3Blob1Blk_46.toList, p3Blob1Blk_47.toList]
private def p3PrefDst_5 : List (List UInt8) := [p3PrefBlk_40.toList, p3PrefBlk_41.toList, p3PrefBlk_42.toList, p3PrefBlk_43.toList, p3PrefBlk_44.toList, p3PrefBlk_45.toList, p3PrefBlk_46.toList, p3PrefBlk_47.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_5 : p3PrefRem_5 ++ p3PrefSrc_5.flatten = p3PrefDst_5.flatten ++ p3PrefRem_6 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_6 : List (List UInt8) := [p3Blob1Blk_48.toList, p3Blob1Blk_49.toList, p3Blob1Blk_50.toList, p3Blob1Blk_51.toList, p3Blob1Blk_52.toList, p3Blob1Blk_53.toList, p3Blob1Blk_54.toList, p3Blob1Blk_55.toList]
private def p3PrefDst_6 : List (List UInt8) := [p3PrefBlk_48.toList, p3PrefBlk_49.toList, p3PrefBlk_50.toList, p3PrefBlk_51.toList, p3PrefBlk_52.toList, p3PrefBlk_53.toList, p3PrefBlk_54.toList, p3PrefBlk_55.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_6 : p3PrefRem_6 ++ p3PrefSrc_6.flatten = p3PrefDst_6.flatten ++ p3PrefRem_7 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_7 : List (List UInt8) := [p3Blob1Blk_56.toList, p3Blob1Blk_57.toList, p3Blob1Blk_58.toList, p3Blob1Blk_59.toList, p3Blob1Blk_60.toList, p3Blob1Blk_61.toList, p3Blob1Blk_62.toList, p3Blob1Blk_63.toList]
private def p3PrefDst_7 : List (List UInt8) := [p3PrefBlk_56.toList, p3PrefBlk_57.toList, p3PrefBlk_58.toList, p3PrefBlk_59.toList, p3PrefBlk_60.toList, p3PrefBlk_61.toList, p3PrefBlk_62.toList, p3PrefBlk_63.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_7 : p3PrefRem_7 ++ p3PrefSrc_7.flatten = p3PrefDst_7.flatten ++ p3PrefRem_8 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_8 : List (List UInt8) := [p3Blob1Blk_64.toList, p3Blob1Blk_65.toList, p3Blob1Blk_66.toList, p3Blob1Blk_67.toList, p3Blob1Blk_68.toList, p3Blob1Blk_69.toList, p3Blob1Blk_70.toList, p3Blob1Blk_71.toList]
private def p3PrefDst_8 : List (List UInt8) := [p3PrefBlk_64.toList, p3PrefBlk_65.toList, p3PrefBlk_66.toList, p3PrefBlk_67.toList, p3PrefBlk_68.toList, p3PrefBlk_69.toList, p3PrefBlk_70.toList, p3PrefBlk_71.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_8 : p3PrefRem_8 ++ p3PrefSrc_8.flatten = p3PrefDst_8.flatten ++ p3PrefRem_9 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_9 : List (List UInt8) := [p3Blob1Blk_72.toList, p3Blob1Blk_73.toList, p3Blob1Blk_74.toList, p3Blob1Blk_75.toList, p3Blob1Blk_76.toList, p3Blob1Blk_77.toList, p3Blob1Blk_78.toList, p3Blob1Blk_79.toList]
private def p3PrefDst_9 : List (List UInt8) := [p3PrefBlk_72.toList, p3PrefBlk_73.toList, p3PrefBlk_74.toList, p3PrefBlk_75.toList, p3PrefBlk_76.toList, p3PrefBlk_77.toList, p3PrefBlk_78.toList, p3PrefBlk_79.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_9 : p3PrefRem_9 ++ p3PrefSrc_9.flatten = p3PrefDst_9.flatten ++ p3PrefRem_10 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_10 : List (List UInt8) := [p3Blob1Blk_80.toList, p3Blob1Blk_81.toList, p3Blob1Blk_82.toList, p3Blob1Blk_83.toList, p3Blob1Blk_84.toList, p3Blob1Blk_85.toList, p3Blob1Blk_86.toList, p3Blob1Blk_87.toList]
private def p3PrefDst_10 : List (List UInt8) := [p3PrefBlk_80.toList, p3PrefBlk_81.toList, p3PrefBlk_82.toList, p3PrefBlk_83.toList, p3PrefBlk_84.toList, p3PrefBlk_85.toList, p3PrefBlk_86.toList, p3PrefBlk_87.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_10 : p3PrefRem_10 ++ p3PrefSrc_10.flatten = p3PrefDst_10.flatten ++ p3PrefRem_11 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_11 : List (List UInt8) := [p3Blob1Blk_88.toList, p3Blob1Blk_89.toList, p3Blob1Blk_90.toList, p3Blob1Blk_91.toList, p3Blob1Blk_92.toList, p3Blob1Blk_93.toList, p3Blob1Blk_94.toList, p3Blob1Blk_95.toList]
private def p3PrefDst_11 : List (List UInt8) := [p3PrefBlk_88.toList, p3PrefBlk_89.toList, p3PrefBlk_90.toList, p3PrefBlk_91.toList, p3PrefBlk_92.toList, p3PrefBlk_93.toList, p3PrefBlk_94.toList, p3PrefBlk_95.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_11 : p3PrefRem_11 ++ p3PrefSrc_11.flatten = p3PrefDst_11.flatten ++ p3PrefRem_12 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_12 : List (List UInt8) := [p3Blob1Blk_96.toList, p3Blob1Blk_97.toList, p3Blob1Blk_98.toList, p3Blob1Blk_99.toList, p3Blob1Blk_100.toList, p3Blob1Blk_101.toList, p3Blob1Blk_102.toList, p3Blob1Blk_103.toList]
private def p3PrefDst_12 : List (List UInt8) := [p3PrefBlk_96.toList, p3PrefBlk_97.toList, p3PrefBlk_98.toList, p3PrefBlk_99.toList, p3PrefBlk_100.toList, p3PrefBlk_101.toList, p3PrefBlk_102.toList, p3PrefBlk_103.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_12 : p3PrefRem_12 ++ p3PrefSrc_12.flatten = p3PrefDst_12.flatten ++ p3PrefRem_13 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_13 : List (List UInt8) := [p3Blob1Blk_104.toList, p3Blob1Blk_105.toList, p3Blob1Blk_106.toList, p3Blob1Blk_107.toList, p3Blob1Blk_108.toList, p3Blob1Blk_109.toList, p3Blob1Blk_110.toList, p3Blob1Blk_111.toList]
private def p3PrefDst_13 : List (List UInt8) := [p3PrefBlk_104.toList, p3PrefBlk_105.toList, p3PrefBlk_106.toList, p3PrefBlk_107.toList, p3PrefBlk_108.toList, p3PrefBlk_109.toList, p3PrefBlk_110.toList, p3PrefBlk_111.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_13 : p3PrefRem_13 ++ p3PrefSrc_13.flatten = p3PrefDst_13.flatten ++ p3PrefRem_14 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_14 : List (List UInt8) := [p3Blob1Blk_112.toList, p3Blob1Blk_113.toList, p3Blob1Blk_114.toList, p3Blob1Blk_115.toList, p3Blob1Blk_116.toList, p3Blob1Blk_117.toList, p3Blob1Blk_118.toList, p3Blob1Blk_119.toList]
private def p3PrefDst_14 : List (List UInt8) := [p3PrefBlk_112.toList, p3PrefBlk_113.toList, p3PrefBlk_114.toList, p3PrefBlk_115.toList, p3PrefBlk_116.toList, p3PrefBlk_117.toList, p3PrefBlk_118.toList, p3PrefBlk_119.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_14 : p3PrefRem_14 ++ p3PrefSrc_14.flatten = p3PrefDst_14.flatten ++ p3PrefRem_15 := by apply p3EqChunkStreams_with_rem 200; decide
private def p3PrefSrc_15 : List (List UInt8) := [p3Blob1Blk_120.toList, p3Blob1Blk_121.toList, p3Blob1Blk_122.toList, p3Blob1Blk_123.toList, p3Blob1Blk_124.toList, p3Blob1Blk_125.toList, p3Blob1Last58.toList]
private def p3PrefDst_15 : List (List UInt8) := [p3PrefBlk_120.toList, p3PrefBlk_121.toList, p3PrefBlk_122.toList, p3PrefBlk_123.toList, p3PrefBlk_124.toList, p3PrefBlk_125.toList, p3PrefLast61.toList]
set_option maxRecDepth 40000 in
private theorem p3PrefAlign_15 : p3PrefRem_15 ++ p3PrefSrc_15.flatten = p3PrefDst_15.flatten := by have h := p3EqChunkStreams_sound 200 p3PrefRem_15 p3PrefSrc_15 [] p3PrefDst_15 (by decide); simpa using h
set_option maxRecDepth 20000 in
private theorem p3PrefSrc_eq_concat : [0x4d, 0xba, 0x1f] :: (p3Blob1First126 ++ [p3Blob1Last58]).map Array.toList = p3PrefSrc_0 ++ p3PrefSrc_1 ++ p3PrefSrc_2 ++ p3PrefSrc_3 ++ p3PrefSrc_4 ++ p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15 := rfl
set_option maxRecDepth 20000 in
private theorem p3PrefDst_eq_concat : (p3PrefFirst126 ++ [p3PrefLast61]).map Array.toList = p3PrefDst_0 ++ p3PrefDst_1 ++ p3PrefDst_2 ++ p3PrefDst_3 ++ p3PrefDst_4 ++ p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15 := rfl
private theorem p3PrefData_eq : (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1).data = flattenChunks (p3PrefFirst126 ++ [p3PrefLast61]) := by
  apply Array.toList_inj.mp; rw [p3_ba_data_append, Array.toList_append]
  change [0x4d, 0xba, 0x1f] ++ (flattenChunks (p3Blob1First126 ++ [p3Blob1Last58])).toList = (flattenChunks (p3PrefFirst126 ++ [p3PrefLast61])).toList
  rw [p3_flattenChunks_toList, p3_flattenChunks_toList]
  change ([0x4d, 0xba, 0x1f] :: (p3Blob1First126 ++ [p3Blob1Last58]).map Array.toList).flatten = _
  rw [p3PrefSrc_eq_concat, p3PrefDst_eq_concat]
  have hChain : p3PrefRem_0 ++ (p3PrefSrc_0 ++ p3PrefSrc_1 ++ p3PrefSrc_2 ++ p3PrefSrc_3 ++ p3PrefSrc_4 ++ p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15).flatten = (p3PrefDst_0 ++ p3PrefDst_1 ++ p3PrefDst_2 ++ p3PrefDst_3 ++ p3PrefDst_4 ++ p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15).flatten := by
    have hp_14 := p3_stream_step_eq p3PrefRem_14 p3PrefRem_15 p3PrefSrc_14 (p3PrefSrc_15) p3PrefDst_14 (p3PrefDst_15) p3PrefAlign_14 p3PrefAlign_15
    have hp_13 := p3_stream_step_eq p3PrefRem_13 p3PrefRem_14 p3PrefSrc_13 (p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_13 (p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_13 hp_14
    have hp_12 := p3_stream_step_eq p3PrefRem_12 p3PrefRem_13 p3PrefSrc_12 (p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_12 (p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_12 hp_13
    have hp_11 := p3_stream_step_eq p3PrefRem_11 p3PrefRem_12 p3PrefSrc_11 (p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_11 (p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_11 hp_12
    have hp_10 := p3_stream_step_eq p3PrefRem_10 p3PrefRem_11 p3PrefSrc_10 (p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_10 (p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_10 hp_11
    have hp_9 := p3_stream_step_eq p3PrefRem_9 p3PrefRem_10 p3PrefSrc_9 (p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_9 (p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_9 hp_10
    have hp_8 := p3_stream_step_eq p3PrefRem_8 p3PrefRem_9 p3PrefSrc_8 (p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_8 (p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_8 hp_9
    have hp_7 := p3_stream_step_eq p3PrefRem_7 p3PrefRem_8 p3PrefSrc_7 (p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_7 (p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_7 hp_8
    have hp_6 := p3_stream_step_eq p3PrefRem_6 p3PrefRem_7 p3PrefSrc_6 (p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_6 (p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_6 hp_7
    have hp_5 := p3_stream_step_eq p3PrefRem_5 p3PrefRem_6 p3PrefSrc_5 (p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_5 (p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_5 hp_6
    have hp_4 := p3_stream_step_eq p3PrefRem_4 p3PrefRem_5 p3PrefSrc_4 (p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_4 (p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_4 hp_5
    have hp_3 := p3_stream_step_eq p3PrefRem_3 p3PrefRem_4 p3PrefSrc_3 (p3PrefSrc_4 ++ p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_3 (p3PrefDst_4 ++ p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_3 hp_4
    have hp_2 := p3_stream_step_eq p3PrefRem_2 p3PrefRem_3 p3PrefSrc_2 (p3PrefSrc_3 ++ p3PrefSrc_4 ++ p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_2 (p3PrefDst_3 ++ p3PrefDst_4 ++ p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_2 hp_3
    have hp_1 := p3_stream_step_eq p3PrefRem_1 p3PrefRem_2 p3PrefSrc_1 (p3PrefSrc_2 ++ p3PrefSrc_3 ++ p3PrefSrc_4 ++ p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_1 (p3PrefDst_2 ++ p3PrefDst_3 ++ p3PrefDst_4 ++ p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_1 hp_2
    have hp_0 := p3_stream_step_eq p3PrefRem_0 p3PrefRem_1 p3PrefSrc_0 (p3PrefSrc_1 ++ p3PrefSrc_2 ++ p3PrefSrc_3 ++ p3PrefSrc_4 ++ p3PrefSrc_5 ++ p3PrefSrc_6 ++ p3PrefSrc_7 ++ p3PrefSrc_8 ++ p3PrefSrc_9 ++ p3PrefSrc_10 ++ p3PrefSrc_11 ++ p3PrefSrc_12 ++ p3PrefSrc_13 ++ p3PrefSrc_14 ++ p3PrefSrc_15) p3PrefDst_0 (p3PrefDst_1 ++ p3PrefDst_2 ++ p3PrefDst_3 ++ p3PrefDst_4 ++ p3PrefDst_5 ++ p3PrefDst_6 ++ p3PrefDst_7 ++ p3PrefDst_8 ++ p3PrefDst_9 ++ p3PrefDst_10 ++ p3PrefDst_11 ++ p3PrefDst_12 ++ p3PrefDst_13 ++ p3PrefDst_14 ++ p3PrefDst_15) p3PrefAlign_0 hp_1
    simpa only [List.append_assoc] using hp_0
  simpa [p3PrefRem_0] using hChain
private def p3PrefShaChunks : List (Array UInt8) := p3PrefFirst126 ++ [p3PrefPadBlk0, p3PrefPadBlk1]
set_option maxRecDepth 20000 in
private theorem p3PrefShaChunks_len : ∀ c ∈ p3PrefShaChunks, c.size = 64 := by
  have hall : p3PrefShaChunks.all (fun c => c.size == 64) = true := by
    unfold p3PrefShaChunks p3PrefFirst126 p3PrefFirst124; simp only [List.all_append]; decide
  intro c hc; exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
set_option maxRecDepth 20000 in
private theorem p3PrefFirst126_size : (flattenChunks p3PrefFirst126).size = 8064 := by rw [p3_flattenChunks_size_sum]; decide
set_option maxRecDepth 20000 in
private theorem p3PrefPad_eq : (p3PrefLast61.push 0x80) ++ (List.replicate 58 (0x00 : UInt8)).toArray ++ (Sha256.uint64ToBytesBE ((8064 + 61).toUInt64 * 8)).toArray = p3PrefPadBlk0 ++ p3PrefPadBlk1 := by decide
private theorem p3PrefShaChunks_flat : flattenChunks p3PrefShaChunks = Sha256.padBytes (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1).data := by
  rw [p3PrefData_eq]
  change flattenChunks (p3PrefFirst126 ++ [p3PrefPadBlk0, p3PrefPadBlk1]) = Sha256.padBytes (flattenChunks (p3PrefFirst126 ++ [p3PrefLast61]))
  rw [p3_flattenChunks_append, p3_flattenChunks_append, p3_flattenChunks_singleton]
  have hpair : flattenChunks [p3PrefPadBlk0, p3PrefPadBlk1] = p3PrefPadBlk0 ++ p3PrefPadBlk1 := by
    change flattenChunks ([p3PrefPadBlk0] ++ [p3PrefPadBlk1]) = _
    rw [p3_flattenChunks_append, p3_flattenChunks_singleton, p3_flattenChunks_singleton]
  rw [hpair]
  have hpre : (flattenChunks p3PrefFirst126).size % 64 = 0 := by rw [p3PrefFirst126_size]
  have hlast : p3PrefLast61.size = 61 := by decide
  rw [p3Pref_padBytes_append_last (flattenChunks p3PrefFirst126) p3PrefLast61 hpre hlast, p3PrefFirst126_size, p3PrefPad_eq]
theorem plonky3D28_sha256_pref : Sha256.sha256 (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1) = plonky3D28_prefHash := by
  unfold Sha256.sha256
  rw [sha256Arr_eq_foldl_chunks (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1).data p3PrefShaChunks p3PrefShaChunks_len p3PrefShaChunks_flat]
  have hfold : p3PrefShaChunks.foldl (fun acc blk => Sha256.compressBlock acc blk 0) Sha256.hInit = p3PrefShaSt_32 := by
    unfold p3PrefShaChunks p3PrefFirst126 p3PrefFirst124
    change (p3PrefBlkBatch_0 ++ p3PrefBlkBatch_4 ++ p3PrefBlkBatch_8 ++ p3PrefBlkBatch_12 ++ p3PrefBlkBatch_16 ++ p3PrefBlkBatch_20 ++ p3PrefBlkBatch_24 ++ p3PrefBlkBatch_28 ++ p3PrefBlkBatch_32 ++ p3PrefBlkBatch_36 ++ p3PrefBlkBatch_40 ++ p3PrefBlkBatch_44 ++ p3PrefBlkBatch_48 ++ p3PrefBlkBatch_52 ++ p3PrefBlkBatch_56 ++ p3PrefBlkBatch_60 ++ p3PrefBlkBatch_64 ++ p3PrefBlkBatch_68 ++ p3PrefBlkBatch_72 ++ p3PrefBlkBatch_76 ++ p3PrefBlkBatch_80 ++ p3PrefBlkBatch_84 ++ p3PrefBlkBatch_88 ++ p3PrefBlkBatch_92 ++ p3PrefBlkBatch_96 ++ p3PrefBlkBatch_100 ++ p3PrefBlkBatch_104 ++ p3PrefBlkBatch_108 ++ p3PrefBlkBatch_112 ++ p3PrefBlkBatch_116 ++ p3PrefBlkBatch_120 ++ [p3PrefBlk_124, p3PrefBlk_125, p3PrefPadBlk0, p3PrefPadBlk1]).foldl (fun acc blk => Sha256.compressBlock acc blk 0) p3PrefShaSt_0 = p3PrefShaSt_32
    simp only [List.foldl_append, p3PrefShaBatch_ok_0, p3PrefShaBatch_ok_1, p3PrefShaBatch_ok_2, p3PrefShaBatch_ok_3, p3PrefShaBatch_ok_4, p3PrefShaBatch_ok_5, p3PrefShaBatch_ok_6, p3PrefShaBatch_ok_7, p3PrefShaBatch_ok_8, p3PrefShaBatch_ok_9, p3PrefShaBatch_ok_10, p3PrefShaBatch_ok_11, p3PrefShaBatch_ok_12, p3PrefShaBatch_ok_13, p3PrefShaBatch_ok_14, p3PrefShaBatch_ok_15, p3PrefShaBatch_ok_16, p3PrefShaBatch_ok_17, p3PrefShaBatch_ok_18, p3PrefShaBatch_ok_19, p3PrefShaBatch_ok_20, p3PrefShaBatch_ok_21, p3PrefShaBatch_ok_22, p3PrefShaBatch_ok_23, p3PrefShaBatch_ok_24, p3PrefShaBatch_ok_25, p3PrefShaBatch_ok_26, p3PrefShaBatch_ok_27, p3PrefShaBatch_ok_28, p3PrefShaBatch_ok_29, p3PrefShaBatch_ok_30, p3PrefShaBatch_ok_31]
  dsimp only; rw [hfold]; decide
end CashVM.Plonky3D28Bytes
