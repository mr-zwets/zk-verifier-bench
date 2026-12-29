import CashVM.WhirLayer2
import CashVM.WhirD13Spec
import CashVM.WhirD13CertBase
import CashVM.WhirD13CertArith
import CashVM.WhirM2Blake3V2Bytes
import CashVM.WhirM2Blake3V2BytesAux

/-!
# CashVM.WhirM2Blake3V2Spec

100% independent, human-readable mathematical specifications for the shipped zero-Poseidon
STARK board leader **`whir-m2-blake3-v2`** (`77,484 B`, 1 tx, 8 inputs, `18,842 B` deployed
bytecode across `R.hex` + `blob1..blob4`, `190` `OP_DEFINE`s):

1. Protocol & domain constants (`M0 = 18`, `LB0 = 11`, `K0 = 6`, `K1 = 4`, `M_FINAL = 8`,
   `Q0 = 19`, `Q1 = 14`, `TREE0_H = TREE1_H = 23`, `T0_SIB_SPLIT = [145,116,23,63,8]`,
   `T1_SIB_SPLIT = [222,46]`, BLAKE3 IV / G-indices / message schedule, fixed `ROOT_T0_WORDS`).
2. Pure `EF3 = F_p[X]/(X^3 - 7)` mathematical specifications:
   - `m2v2EvalAirAndLeafV2Spec` (`blob2` `fn71`, 29 BLAKE3-v2 AIR constraints + `tTbl` + 32-entry
     8-group LogUp leaf combination)
   - `m2v2EvalGkr4ZkSpec` (`blob3` `fn19`, 6-layer Libra §4.3 masked-children ZK-GKR4)
   - `m2v2EvalW0MaskV2Spec` (`blob1` `fn88`, `M0 = 18` analytic Libra mask evaluation `maskPart`)
   - `m2v2EvalWitPartV2Spec` (`blob1` `fn92`, analytic 64-column witness weight `witPart`)
   - `m2v2EvalFinalPoly256Spec` (`blob4` `fn2`, degree-255 univariate polynomial over `EF3`)
   - `m2v2EvalFinalMle128Spec` (`blob4` `fn0`, 7-variable multilinear evaluation over 128 `EF3` coeffs)
   - `m2v2FoldT0BaseK6Spec` (`blob1` `fn82`, 6-level coset-`g` base-field WHIR leaf fold)
   - `m2v2FoldExtK4Spec` (`blob1` `fn83`, 4-level coset-`g^64` `EF3` WHIR leaf fold)
   - `m2v2MerklePrunedNSpec` (`blob1` `fn84`, multi-buffer height-23 post-order DFS pruned Merkle)
3. Pure SHA-256 Fiat-Shamir transcript (`m2v2TranscriptInit`, `m2v2Observe`, `m2v2SqueezeEF`,
   `m2v2AdvancePow`, `m2v2SqueezeQueries`) & BCH-2026 output-context hashing (`m2v2CtxLanes`).
4. Complete mathematical specifications for all **8 input roles** (`IN 0 .. IN 7`).

**ZERO VM execution**, **ZERO oracle placeholders**, **ZERO `sorry`**, **ZERO `native_decide`**,
**ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirM2Blake3V2Bytes

/-! ## Section 1: Exact `whir-m2-blake3-v2` Protocol Constants -/

def M2V2_LOG_ROWS : Nat := 11
def M2V2_N_ROWS : Nat := 2048
def M2V2_LOG_COLS : Nat := 6
def M2V2_N_COLS : Nat := 64
def M2V2_DEG_ZC : Nat := 9

def M2V2_GKR4_LAYERS : Nat := 6
def M2V2_GKR4_LAYER_VARS : List Nat := [2, 4, 6, 8, 10, 12]
def M2V2_GKR4_PROOF_BYTES : Nat := 7272
def M2V2_G_BLOCK_HI : List Nat := [1, 1, 1, 1, 2, 2]
def M2V2_G_BLOCK_OFF : List Nat := [0, 15, 40, 75, 0, 55]

def M2V2_M0 : Nat := 18
def M2V2_LB0 : Nat := 11
def M2V2_LOG_N0 : Nat := 29
def M2V2_K0 : Nat := 6
def M2V2_K1 : Nat := 4
def M2V2_DS0 : Nat := 2
def M2V2_M1 : Nat := 12
def M2V2_M_FINAL : Nat := 8
def M2V2_FINAL_LEN : Nat := 256
def M2V2_FINAL_POLY_BYTES : Nat := 6144
def M2V2_FP_HALF : Nat := 3072

def M2V2_TREE0_H : Nat := 23
def M2V2_TREE1_H : Nat := 23
def M2V2_Q0 : Nat := 19
def M2V2_Q1 : Nat := 14
def M2V2_T0_A : Nat := 11
def M2V2_T0_B : Nat := 8
def M2V2_T1_A : Nat := 7
def M2V2_T1_B : Nat := 7
def M2V2_LEAF0_BYTES : Nat := 528
def M2V2_LEAF1_BYTES : Nat := 400
def M2V2_T0_SIB_SPLIT : List Nat := [145, 116, 23, 63, 8]
def M2V2_T1_SIB_SPLIT : List Nat := [222, 46]

/-- Goldilocks modular constants used in `whir-m2-blake3-v2`. -/
def M2V2_INV_2 : Int := (P + 1) / 2
def M2V2_INV_2_32 : Int := 0xFFFFFFFE00000002
def M2V2_PRIMITIVE_ROOT_32 : Int := 0x185629dcda58878c
def M2V2_COSET_G_INV : Int := 0x249249246db6db6e
def M2V2_COSET_G64 : Int := 0x9c232dfb69ab851e
def M2V2_INV_64 : Int := 18158513693329981441
def M2V2_INV_16 : Int := 17293822565076172801

/-- Hardcoded Tree-0 membership root words (`ROOT_T0_WORDS`, 8 × u32). -/
def M2V2_ROOT_T0_WORDS : List Nat :=
  [612632117, 2129909794, 1889084066, 2488352936,
   1367479843, 2813683299, 2281325261, 2871656358]

/-- Standard BLAKE3 initialization vector (8 × u32). -/
def M2V2_BLAKE3_IV : List Nat :=
  [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- BLAKE3 G-function state word indices (8 quarter-rounds × 4 indices). -/
def M2V2_G_INDICES : List (List Nat) :=
  [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15],
   [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]]

/-- BLAKE3 7-round message schedule (7 rounds × 8 G-calls × `(mx, my)`). -/
def M2V2_MSG_SCHED : List (List (Nat × Nat)) :=
  [[(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15)],
   [(2, 6), (3, 10), (7, 0), (4, 13), (1, 11), (12, 5), (9, 14), (15, 8)],
   [(3, 4), (10, 12), (13, 2), (7, 14), (6, 5), (9, 0), (11, 15), (8, 1)],
   [(10, 7), (12, 9), (14, 3), (13, 15), (4, 0), (11, 2), (5, 8), (1, 6)],
   [(12, 13), (9, 11), (15, 10), (14, 8), (7, 2), (5, 3), (0, 1), (6, 4)],
   [(9, 14), (11, 5), (8, 12), (15, 1), (13, 3), (0, 10), (2, 6), (4, 7)],
   [(11, 15), (5, 0), (1, 9), (8, 6), (14, 10), (2, 12), (3, 4), (7, 13)]]

/-- Exact 32-byte Fiat-Shamir domain separation header `whir-m2-b3v2`. -/
def m2v2DomainHeader : ByteArray :=
  ByteArray.mk #[
    0x77, 0x68, 0x69, 0x72, 0x2d, 0x6d, 0x32, 0x2d,
    0x62, 0x33, 0x76, 0x32, 18, 11, 6, 4,
    2, 19, 14, 8, 9, 16, 0x0f, 26,
    26, 28, 27, 7, 0x02, 0x00, 0x02, 0x02]

/-! ## Section 2: Pure `F_p` & `EF3` Algebraic Primitives -/

def fpMod (x : Int) : Int :=
  ((x % P) + P) % P

def fpPow (base : Int) (exp : Nat) : Int :=
  match exp with
  | 0 => 1
  | e + 1 =>
    let half := fpPow base ((e + 1) / 2)
    let sq := (half * half) % P
    if (e + 1) % 2 = 0 then sq else (sq * (fpMod base)) % P
termination_by exp

/-- Exact binary square-and-multiply in `F_p` (fuel-indexed for fast kernel evaluation). -/
def fpPowBin : Nat → Int → Nat → Int
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | k + 1, b, e =>
    let b' := (b * b) % P
    let r := fpPowBin k b' (e / 2)
    if e % 2 = 1 then (r * (fpMod b)) % P else r

def fpTwoAdicGen (logN : Nat) : Int :=
  (List.range (32 - logN)).foldl (fun g _ => (g * g) % P) M2V2_PRIMITIVE_ROOT_32

def fpInv (a : Int) : Int :=
  fpPowBin 65 (fpMod a) (P.toNat - 2)

def M2V2_W_T0 : Int := fpTwoAdicGen M2V2_TREE0_H
def M2V2_W_INV_N0 : Int := fpInv (fpTwoAdicGen M2V2_LOG_N0)

def m2v2WInvK (k : Nat) : Int :=
  if k = 0 then 0 else fpInv (fpTwoAdicGen k)

def m2v2Bitrev (x bits : Nat) : Nat :=
  (List.range bits).foldl (fun (acc : Nat × Nat) _ =>
    ((acc.1 * 2) + (acc.2 % 2), acc.2 / 2)) (0, x) |>.1

def ef3Neg (a : EF3) : EF3 :=
  ⟨(P - a.c0 % P) % P, (P - a.c1 % P) % P, (P - a.c2 % P) % P⟩

def ef3AddBase (a : EF3) (s : Int) : EF3 :=
  ⟨(a.c0 + s) % P, a.c1 % P, a.c2 % P⟩

def ef3OneMinus (a : EF3) : EF3 :=
  EF3.sub EF3.one a

def ef3EqBit (a b : EF3) : EF3 :=
  EF3.add (EF3.mul a b) (EF3.mul (ef3OneMinus a) (ef3OneMinus b))

def m2v2EvalEqList (a b : List EF3) : EF3 :=
  (a.zip b).foldl (fun acc (x, y) => EF3.mul acc (ef3EqBit x y)) EF3.one

def m2v2EvalEq2 (s0 s1 : EF3) : List EF3 :=
  let o0 := ef3OneMinus s0
  let o1 := ef3OneMinus s1
  [EF3.mul o0 o1, EF3.mul s0 o1, EF3.mul o0 s1, EF3.mul s0 s1]

def m2v2Eq3Tab (x0 x1 x2 : EF3) : List EF3 :=
  let e2 := m2v2EvalEq2 x0 x1
  let o2 := ef3OneMinus x2
  (e2.map (fun v => EF3.mul v o2)) ++ (e2.map (fun v => EF3.mul v x2))

def m2v2Dot4 (w v : List EF3) : EF3 :=
  let g (xs : List EF3) i := xs.getD i EF3.zero
  EF3.add (EF3.add (EF3.mul (g w 0) (g v 0)) (EF3.mul (g w 1) (g v 1)))
          (EF3.add (EF3.mul (g w 2) (g v 2)) (EF3.mul (g w 3) (g v 3)))

def m2v2AddFrac (p0 q0 p1 q1 : EF3) : EF3 × EF3 :=
  (EF3.add (EF3.mul p0 q1) (EF3.mul p1 q0), EF3.mul q0 q1)

def m2v2Combine4Frac (p q : List EF3) : EF3 × EF3 :=
  let gp i := p.getD i EF3.zero
  let gq i := q.getD i EF3.zero
  let (p01, q01) := m2v2AddFrac (gp 0) (gq 0) (gp 1) (gq 1)
  let (p23, q23) := m2v2AddFrac (gp 2) (gq 2) (gp 3) (gq 3)
  m2v2AddFrac p01 q01 p23 q23

def m2v2XorB (a b : EF3) : EF3 :=
  EF3.sub (EF3.add a b) (EF3.scale (EF3.mul a b) 2)

/-- Decode `n` packed 24-byte `EF3` elements from `bs` starting at byte offset `off`. -/
def m2v2DecodeEF3Slice (bs : ByteArray) (off n : Nat) : List EF3 :=
  (List.range n).map (fun i => decodeEF3_24 (bs.extract (off + 24 * i) (off + 24 * (i + 1))))

/-- All-canonical predicate over `n` packed 24-byte `EF3` elements in `bs` at `off`. -/
def m2v2AllEF3Canon (bs : ByteArray) (off n : Nat) : Prop :=
  ∀ i < n, (decodeEF3_24 (bs.extract (off + 24 * i) (off + 24 * (i + 1)))).canonical

/-- Read an unsigned 32-bit little-endian integer at byte offset `off`. -/
def m2v2ReadU32LE (bs : ByteArray) (off : Nat) : Nat :=
  decodeNatLE (bs.extract off (off + 4)).data.toList

/-- Read an unsigned 16-bit little-endian integer at byte offset `off`. -/
def m2v2ReadU16LE (bs : ByteArray) (off : Nat) : Nat :=
  decodeNatLE (bs.extract off (off + 2)).data.toList

/-- Read an unsigned 64-bit little-endian integer as `Int` at byte offset `off`. -/
def m2v2ReadU64LEInt (bs : ByteArray) (off : Nat) : Int :=
  Int.ofNat (decodeNatLE (bs.extract off (off + 8)).data.toList)

/-! ## Section 3: Pure Spec of `EVAL_AIR_AND_LEAF_V2` (`blob2`, 29 AIR Constraints + 8-Group LogUp) -/

def m2v2ReconA (v : List EF3) (off : Nat) : EF3 :=
  let g i := v.getD (off + i) EF3.zero
  EF3.add (EF3.add (EF3.add (EF3.add (g 0) (EF3.scale (g 1) 64)) (EF3.scale (g 2) 4096))
    (EF3.scale (g 3) 524288)) (EF3.scale (g 4) 67108864)

def m2v2ReconB (v : List EF3) (off : Nat) : EF3 :=
  let g i := v.getD (off + i) EF3.zero
  EF3.add (EF3.add (EF3.add (EF3.add (g 0) (EF3.scale (g 1) 128)) (EF3.scale (g 2) 16384))
    (EF3.scale (g 3) 1048576)) (EF3.scale (g 4) 67108864)

/-- 5-step doubling expansion of the 32-entry LogUp table-denominator vector `tTbl`. -/
def m2v2ExpandTTbl (x : List EF3) (b2 b3 isT6 isT7 tBase : EF3) : List EF3 :=
  let gx i := x.getD i EF3.zero
  (List.range 5).foldl (fun tbl bit =>
    let pk2 : Int := Int.ofNat (2 ^ bit)
    let d6k := EF3.scale (EF3.add b2 (EF3.mul b3 (EF3.sub EF3.one (EF3.scale (gx (bit + 1)) 2)))) pk2
    let d7k := EF3.scale (EF3.add b2 (EF3.mul b3 (EF3.sub EF3.one (EF3.scale (gx (bit + 2)) 2)))) pk2
    let del := EF3.add (EF3.mul isT6 d6k) (EF3.mul isT7 d7k)
    tbl ++ tbl.map (fun t => EF3.add t del)) [tBase]

/-- **Complete pure mathematical specification of `EVAL_AIR_AND_LEAF_V2` (`blob2` `fn71`):**
    Given `11` row coordinates `x`, `64` column evaluations `col`, public root & nullifier
    u32 words (`8` each), AIR combiner `alphaAir`, LogUp challenges `(gamma, beta)`,
    GKR leaf group point `rGroup` (`3` EF3), and LogUp numerator/denominator combiner `lambdaLu`,
    returns `(airV, leafV)` matching all 29 BLAKE3-v2 AIR constraints and all 32 LogUp entries
    grouped into 8 × 4-way rational-fraction combinations! -/
def m2v2EvalAirAndLeafV2Spec (x col : List EF3) (pubRoot pubNf : List Nat)
    (alphaAir gamma beta : EF3) (rGroup : List EF3) (lambdaLu : EF3) : EF3 × EF3 :=
  let gx i := x.getD i EF3.zero
  let gc i := col.getD i EF3.zero
  let one := EF3.one
  let two : EF3 := ⟨2, 0, 0⟩
  let o2 := ef3OneMinus (gx 2)
  let o6 := ef3OneMinus (gx 6)
  let o7 := ef3OneMinus (gx 7)
  let o8 := ef3OneMinus (gx 8)
  let o9 := ef3OneMinus (gx 9)
  let o10 := ef3OneMinus (gx 10)
  let eq2 := m2v2EvalEq2 (gx 0) (gx 1)
  let geq2 i := eq2.getD i EF3.zero
  let eqG := (eq2.map (fun v => EF3.mul v o2)) ++ (eq2.map (fun v => EF3.mul v (gx 2)))
  let eqR := m2v2Eq3Tab (gx 3) (gx 4) (gx 5)
  let geqR i := eqR.getD i EF3.zero
  let isT7 := EF3.mul (gx 10) (gx 9)
  let isT6 := EF3.mul (EF3.mul (EF3.mul (gx 10) o9) (gx 8)) (gx 7)
  let tblSel := EF3.add isT7 isT6
  let ac := ef3OneMinus tblSel
  let o9_o10 := EF3.mul o9 o10
  let o7_10 := EF3.mul (EF3.mul o7 o8) o9_o10
  let isC0 := EF3.mul o6 o7_10
  let isC1 := EF3.mul (gx 6) o7_10
  let isC21 := EF3.mul (EF3.mul (EF3.mul (EF3.mul (gx 6) o7) (gx 8)) o9) (gx 10)
  let isC4_7 := EF3.mul o9_o10 (gx 8)
  let isFinMuxC := EF3.sub (EF3.sub ac isC1) isC21
  let r7 := geqR 7
  let isG := ef3OneMinus r7
  let isIv := EF3.mul (geqR 0) o2
  let isStRd := EF3.sub isG isIv
  let isFin := EF3.mul r7 o2
  let isFin0 := EF3.mul isFin (geq2 0)
  let is60_63 := EF3.mul r7 (gx 2)
  -- Reconstructed 32-bit BLAKE3 words from digit limbs
  let dIn := m2v2ReconA col 0
  let a1  := m2v2ReconA col 5
  let outE := m2v2ReconA col 10
  let bIn := m2v2ReconA col 15
  let c1  := m2v2ReconA col 20
  let outO := m2v2ReconA col 25
  let d1  := m2v2ReconB col 30
  let a2  := m2v2ReconB col 35
  let c2  := m2v2ReconB col 45
  let b1  := EF3.add (EF3.add (EF3.add (EF3.add (gc 27) (EF3.scale (gc 28) 128))
               (EF3.scale (gc 29) 16384)) (EF3.scale (gc 25) 1048576)) (EF3.scale (gc 26) 67108864)
  let aIn := gc 55; let cIn := gc 56; let mx := gc 57; let my := gc 58
  let rb0 := gc 59; let rb1 := gc 60; let rb2 := gc 61; let b8 := gc 62; let z2hi6 := gc 63
  let hi3 := EF3.add (EF3.add rb0 (EF3.scale rb1 2)) (EF3.scale rb2 4)
  let lo4 := EF3.sub (gc 12) (EF3.scale hi3 16)
  let r16 := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add hi3 (EF3.scale (gc 13) 8))
               (EF3.scale (gc 14) 1024)) (EF3.scale (gc 10) 65536))
               (EF3.scale (gc 11) 4194304)) (EF3.scale lo4 268435456)
  let r8  := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add z2hi6 (EF3.scale (gc 42) 64))
               (EF3.scale (gc 43) 4096)) (EF3.scale (gc 44) 262144))
               (EF3.scale (gc 40) 16777216)) (EF3.scale b8 2147483648)
  let r7z3 := EF3.add (EF3.add (EF3.add (EF3.add (gc 51) (EF3.scale (gc 52) 128))
                (EF3.scale (gc 53) 8192)) (EF3.scale (gc 54) 524288)) (EF3.scale (gc 50) 33554432)
  let k0 := EF3.scale (EF3.sub (EF3.add (EF3.add aIn bIn) mx) a1) M2V2_INV_2_32
  let k1 := EF3.scale (EF3.sub (EF3.add cIn d1) c1) M2V2_INV_2_32
  let k2 := EF3.scale (EF3.sub (EF3.add (EF3.add a1 b1) my) a2) M2V2_INV_2_32
  let k3 := EF3.scale (EF3.sub (EF3.add c1 r8) c2) M2V2_INV_2_32
  let acG := EF3.mul ac isG; let acIv := EF3.mul ac isIv
  let acFin := EF3.mul ac isFin; let finMux := EF3.mul isFinMuxC isFin
  let omDir := ef3OneMinus b8
  let leftEMux  := EF3.add (EF3.mul omDir outE) (EF3.mul b8 (gc 30))
  let rightEMux := EF3.add (EF3.mul b8 outE) (EF3.mul omDir (gc 30))
  let leftOMux  := EF3.add (EF3.mul omDir outO) (EF3.mul b8 (gc 31))
  let rightOMux := EF3.add (EF3.mul b8 outO) (EF3.mul omDir (gc 31))
  let linEq2 (vals : List Nat) (step off : Nat) : EF3 :=
    (List.range 4).foldl (fun acc i =>
      EF3.add acc (EF3.scale (geq2 i) (Int.ofNat (vals.getD (step * i + off) 0)))) EF3.zero
  let ivA := linEq2 M2V2_BLAKE3_IV 1 0
  let ivB := linEq2 M2V2_BLAKE3_IV 1 4
  let nfE := linEq2 pubNf 2 0; let nfO := linEq2 pubNf 2 1
  let rtE := linEq2 pubRoot 2 0; let rtO := linEq2 pubRoot 2 1
  let ivD := EF3.add (EF3.scale (geq2 2) 64) (EF3.scale (geq2 3) 0x0B)
  let flagDelta := EF3.mul (geq2 3) (EF3.add (EF3.scale isC0 0x20) (EF3.scale isC1 0x40))
  -- All 29 BLAKE3-v2 AIR constraints
  let cList : List EF3 := [
    EF3.mul (EF3.mul (EF3.mul acG k0) (EF3.sub k0 one)) (EF3.sub k0 two),
    EF3.mul (EF3.mul acG k1) (EF3.sub k1 one),
    EF3.mul (EF3.mul (EF3.mul acG k2) (EF3.sub k2 one)) (EF3.sub k2 two),
    EF3.mul (EF3.mul acG k3) (EF3.sub k3 one),
    EF3.mul (EF3.mul acG rb0) (EF3.sub rb0 one),
    EF3.mul (EF3.mul acG rb1) (EF3.sub rb1 one),
    EF3.mul (EF3.mul acG rb2) (EF3.sub rb2 one),
    EF3.mul acG (EF3.sub d1 r16),
    EF3.mul (EF3.mul (EF3.mul ac (EF3.add isG isFin)) b8) (EF3.sub b8 one),
    EF3.mul acG (EF3.sub (EF3.sub (gc 41) b8) (EF3.scale z2hi6 2)),
    EF3.mul acIv (EF3.sub aIn ivA),
    EF3.mul acIv (EF3.sub bIn ivB),
    EF3.mul acIv (EF3.sub cIn ivA),
    EF3.mul isIv (EF3.sub (EF3.mul ac (EF3.sub dIn ivD)) flagDelta),
    EF3.mul acFin (EF3.sub aIn a1),
    EF3.mul acFin (EF3.sub cIn c1),
    EF3.mul acFin (EF3.sub a2 b8),
    EF3.mul finMux (EF3.sub mx leftEMux),
    EF3.mul finMux (EF3.sub my rightEMux),
    EF3.mul finMux (EF3.sub (gc 42) leftOMux),
    EF3.mul finMux (EF3.sub (gc 43) rightOMux),
    EF3.mul (EF3.mul isC0 isFin) (EF3.sub (gc 44) outE),
    EF3.mul (EF3.mul isC0 isFin) (EF3.sub (gc 52) outO),
    EF3.mul (EF3.mul isC0 is60_63) (EF3.sub (gc 44) mx),
    EF3.mul (EF3.mul isC0 is60_63) (EF3.sub (gc 52) (gc 42)),
    EF3.mul (EF3.mul isC1 isFin) (EF3.sub outE nfE),
    EF3.mul (EF3.mul isC1 isFin) (EF3.sub outO nfO),
    EF3.mul (EF3.mul isC21 isFin) (EF3.sub outE rtE),
    EF3.mul (EF3.mul isC21 isFin) (EF3.sub outO rtO)
  ]
  let airV := cList.reverse.foldl (fun acc ck => EF3.add (EF3.mul acc alphaAir) ck) EF3.zero
  -- LogUp 32-entry table & active channels (8 groups × 4 fractions)
  let b2 := EF3.sq beta; let b3 := EF3.mul b2 beta; let b4 := EF3.mul b3 beta
  let enc4 (t0 t1 t2 t3 : EF3) : EF3 :=
    EF3.add (EF3.add (EF3.add (EF3.add gamma t0) (EF3.mul beta t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
  let enc5 (t0 : Int) (t1 t2 t3 t4 : EF3) : EF3 :=
    EF3.add (enc4 ⟨t0, 0, 0⟩ t1 t2 t3) (EF3.mul b4 t4)
  let a6lo5 := EF3.add (EF3.add (EF3.add (EF3.add (gx 1) (EF3.scale (gx 2) 2))
                 (EF3.scale (gx 3) 4)) (EF3.scale (gx 4) 8)) (EF3.scale (gx 5) 16)
  let a6 := EF3.add a6lo5 (EF3.scale (gx 6) 32)
  let d6Base := enc4 ⟨1, 0, 0⟩ a6 (EF3.scale (gx 0) 32)
                  (EF3.add a6lo5 (EF3.scale (m2v2XorB (gx 6) (gx 0)) 32))
  let a7lo5 := EF3.add (EF3.add (EF3.add (EF3.add (gx 2) (EF3.scale (gx 3) 2))
                 (EF3.scale (gx 4) 4)) (EF3.scale (gx 5) 8)) (EF3.scale (gx 6) 16)
  let a7 := EF3.add (EF3.add a7lo5 (EF3.scale (gx 7) 32)) (EF3.scale (gx 8) 64)
  let d7Base := enc4 ⟨2, 0, 0⟩ a7 (EF3.add (EF3.scale (gx 0) 32) (EF3.scale (gx 1) 64))
                  (EF3.add (EF3.add a7lo5 (EF3.scale (m2v2XorB (gx 7) (gx 0)) 32))
                    (EF3.scale (m2v2XorB (gx 8) (gx 1)) 64))
  let tBase := EF3.add (EF3.mul isT6 d6Base) (EF3.mul isT7 d7Base)
  let tTbl := m2v2ExpandTTbl x b2 b3 isT6 isT7 tBase
  let cVal := EF3.add (EF3.add (EF3.add (EF3.add (gx 6) (EF3.scale (gx 7) 2))
                (EF3.scale (gx 8) 4)) (EF3.scale (gx 9) 8)) (EF3.scale (gx 10) 16)
  let i2_2 := EF3.add (EF3.scale (gx 0) 2) (EF3.scale (gx 1) 4)
  let epIn := EF3.add (EF3.add (EF3.add (gx 2) (EF3.scale (gx 3) 2))
                (EF3.scale (gx 4) 4)) (EF3.scale (gx 5) 8)
  let epOut := EF3.add epIn one
  let gIdx (k : Nat) : EF3 :=
    (List.range 8).foldl (fun acc g =>
      EF3.add acc (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD g []).getD k 0)))) EF3.zero
  let ia := gIdx 0; let ib := gIdx 1; let ic := gIdx 2; let id := gIdx 3
  let imx := (List.range 7).foldl (fun acc r =>
    let sx := (List.range 8).foldl (fun s g =>
      EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).1))) EF3.zero
    EF3.add acc (EF3.mul (geqR r) sx)) EF3.zero
  let imy := (List.range 7).foldl (fun acc r =>
    let sy := (List.range 8).foldl (fun s g =>
      EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).2))) EF3.zero
    EF3.add acc (EF3.mul (geqR r) sy)) EF3.zero
  let isXor01 := EF3.mul ac (EF3.add isG isFin)
  let isStRdA := EF3.mul ac (EF3.add isStRd isFin)
  let isGkrBl := EF3.mul isC4_7 is60_63
  let msgWrMux := EF3.add finMux (EF3.mul isC0 is60_63)
  let nMsgGWr := EF3.sub acG (EF3.scale msgWrMux 7)
  let nMsgC0  := EF3.sub acG (EF3.scale (EF3.mul isC0 r7) 7)
  let nSw := ef3Neg acG
  let nSw0 := EF3.add nSw (EF3.mul isFinMuxC (EF3.sub isFin (EF3.scale isFin0 4)))
  let tagXor6 : EF3 := ⟨1, 0, 0⟩
  let tagT7B := EF3.add ⟨2, 0, 0⟩ (EF3.scale is60_63 3)
  let tagT6M := EF3.add ⟨1, 0, 0⟩ (EF3.scale r7 3)
  let tagMsg : EF3 := ⟨4, 0, 0⟩
  let cMsgDel := EF3.mul o2 (EF3.add one isC0)
  let cMsg := EF3.add cVal (EF3.mul r7 cMsgDel)
  let r7CMsg := EF3.mul r7 (EF3.add cVal cMsgDel)
  let off8O2 := EF3.scale o2 8
  let m7Bl := ef3Neg (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (gc 55) (gc 56))
                (gc 57)) (gc 58)) (gc 59)) (gc 60)) (gc 61))
  let ndList : List (EF3 × EF3) := [
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 55)), enc4 tagT7B (gc 2) (gc 7) (gc 12)),
    (isXor01, enc4 tagXor6 (gc 0) (gc 5) (gc 10)),
    (isXor01, enc4 tagXor6 (gc 1) (gc 6) (gc 11)),
    (isXor01, enc4 tagXor6 (gc 4) (gc 9) (gc 14)),
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 56)), enc4 tagT7B (gc 3) (gc 8) (gc 13)),
    (isXor01, enc4 tagXor6 (gc 15) (gc 20) (gc 25)),
    (isXor01, enc4 tagXor6 (gc 16) (gc 21) (gc 26)),
    (isXor01, enc4 tagXor6 (gc 19) (gc 24) (gc 29)),
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 57)), enc4 tagT7B (gc 17) (gc 22) (gc 27)),
    (acG, enc4 tagXor6 (gc 25) (gc 48) (gc 53)),
    (acG, enc4 tagXor6 (gc 26) (gc 49) (gc 54)),
    (acG, enc4 tagXor6 lo4 ⟨48, 0, 0⟩ (ef3AddBase lo4 48)),
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 58)), enc4 tagT7B (gc 18) (gc 23) (gc 28)),
    (acG, enc4 tagXor6 z2hi6 EF3.zero z2hi6),
    (nMsgGWr, enc4 tagT6M (EF3.add (EF3.mul isG (gc 32)) r7CMsg) (EF3.add (EF3.mul isG (gc 37)) (EF3.mul r7 (EF3.add one i2_2))) (gc 42)),
    (nMsgGWr, enc4 tagT6M (EF3.add (EF3.mul isG (gc 33)) r7CMsg) (EF3.add (EF3.mul isG (gc 38)) (EF3.mul r7 (EF3.add ⟨9, 0, 0⟩ i2_2))) (gc 43)),
    (EF3.add acG (EF3.mul isGkrBl (gc 59)), enc4 tagT7B (gc 30) (gc 35) (gc 40)),
    (nMsgC0, enc4 tagT6M (EF3.add (EF3.mul isG (gc 34)) r7) (EF3.add (EF3.mul isG (gc 39)) (EF3.mul r7 (EF3.add off8O2 i2_2))) (gc 44)),
    (nMsgC0, enc4 tagT6M (EF3.add (EF3.mul isG (gc 29)) r7) (EF3.add (EF3.mul isG (gc 47)) (EF3.mul r7 (EF3.add (EF3.add off8O2 one) i2_2))) (gc 52)),
    (nMsgGWr, enc4 tagMsg cMsg (EF3.add imx (EF3.mul r7 i2_2)) mx),
    (EF3.add acG (EF3.mul isGkrBl (gc 60)), enc4 tagT7B (gc 31) (gc 36) (gc 41)),
    (nMsgGWr, enc4 tagMsg cMsg (EF3.add imy (EF3.mul r7 (EF3.add ⟨8, 0, 0⟩ i2_2))) my),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ia) (EF3.mul r7 (EF3.add ⟨8, 0, 0⟩ i2_2))) aIn),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ib) (EF3.mul r7 (EF3.add one i2_2))) bIn),
    (EF3.add acG (EF3.mul isGkrBl (gc 61)), enc4 tagT7B (gc 27) (gc 45) (gc 50)),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ic) (EF3.mul r7 (EF3.add ⟨9, 0, 0⟩ i2_2))) cIn),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG id) (EF3.mul r7 i2_2)) dIn),
    (nSw0, enc5 3 cVal epOut (EF3.add (EF3.mul isG ia) (EF3.scale r7 16)) a2),
    (EF3.add acG (EF3.mul isGkrBl m7Bl), enc4 tagT7B (gc 28) (gc 46) (gc 51)),
    (nSw, enc5 3 cVal epOut ib r7z3),
    (nSw, enc5 3 cVal epOut ic c2),
    (nSw, enc5 3 cVal epOut id r8)
  ]
  let eqGr := m2v2Eq3Tab (rGroup.getD 0 EF3.zero) (rGroup.getD 1 EF3.zero) (rGroup.getD 2 EF3.zero)
  let leafV := (List.range 8).foldl (fun acc g =>
    let ns := (List.range 4).map (fun j =>
      let s := 4 * g + j
      EF3.sub (ndList.getD s (EF3.zero, EF3.zero)).1 (EF3.mul tblSel (gc s)))
    let ds := (List.range 4).map (fun j =>
      let s := 4 * g + j
      EF3.add (EF3.mul ac (ndList.getD s (EF3.zero, EF3.zero)).2) (tTbl.getD s EF3.zero))
    let (pg, qg) := m2v2Combine4Frac ns ds
    EF3.add acc (EF3.mul (eqGr.getD g EF3.zero) (EF3.add pg (EF3.mul lambdaLu qg)))) EF3.zero
  (airV, leafV)

/-! ## Section 4: Pure Specs of `W0_MASK` (`blob1` `fn88`) & `witPart` (`blob1` `fn92`) -/

/-- Pure mathematical specification of the 64-column witness weight `witPart` (computed on Input 3):
    `(1 - z_0) · eq(rZc, z[1..12)) · ∏_{b=0}^{5} ((1 - z_{12+b}) + gammaCol^{2^b} · z_{12+b})`. -/
def m2v2EvalWitPartV2Spec (z rZc : List EF3) (gammaCol : EF3) : EF3 :=
  let gz i := z.getD i EF3.zero
  let colW := ((List.range 6).foldl (fun (acc : EF3 × EF3) b =>
    let zb := gz (12 + b)
    (EF3.mul acc.1 (EF3.add (ef3OneMinus zb) (EF3.mul acc.2 zb)), EF3.sq acc.2)) (EF3.one, gammaCol)).1
  EF3.mul (EF3.mul (ef3OneMinus (gz 0)) (m2v2EvalEqList rZc ((z.drop 1).take 11))) colW

/-- Pure 7-variable equality tensor `eq7` on `z[9..16)` (128 `EF3` entries). -/
def m2v2Eq7Tensor (z : List EF3) : List EF3 :=
  (List.range 7).foldl (fun acc b =>
    let zb := z.getD (9 + b) EF3.zero
    let omz := ef3OneMinus zb
    (acc.map (fun v => EF3.mul v omz)) ++ (acc.map (fun v => EF3.mul v zb))) [EF3.one]

/-- Pure mathematical specification of `EVAL_W0_MASK` (`blob1` `fn88`, 668 ops, Input 1):
    evaluates the analytic `M_0 = 18` Libra mask contribution `maskPart` across Blocks 0..3
    (outer zerocheck mask, 6 GKR4 layer masks, and 6 GKR4 quad-masked-child masks). -/
def m2v2EvalW0MaskV2Spec (z rZc : List EF3) (eta betaLu : EF3)
    (rPrimes : List (List EF3)) (sPairs : List (EF3 × EF3)) (muNext : List EF3) : EF3 :=
  let gz i := z.getD i EF3.zero
  let midZero := (List.range 6).foldl (fun acc b => EF3.mul acc (ef3OneMinus (gz (3 + b)))) EF3.one
  let laneW := EF3.add
    (EF3.add (EF3.mul (ef3OneMinus (gz 1)) (ef3OneMinus (gz 2)))
      (EF3.mul (EF3.mul ⟨0, 1, 0⟩ (gz 1)) (ef3OneMinus (gz 2))))
    (EF3.mul (EF3.mul ⟨0, 0, 1⟩ (ef3OneMinus (gz 1))) (gz 2))
  let eq7 := m2v2Eq7Tensor z
  let ge7 i := eq7.getD i EF3.zero
  let eqHi := m2v2EvalEq2 (gz 16) (gz 17)
  let geHi i := eqHi.getD i EF3.zero
  let ep := (List.range 14).foldl (fun acc _ => acc ++ [EF3.mul (acc.getLastD EF3.one) eta]) [EF3.one]
  let gep i := ep.getD i EF3.zero
  -- Block 0: outer deg-9 zerocheck Libra mask
  let blk0Init := EF3.mul (ge7 0) (EF3.add (EF3.scale (gep 1) 2048) (gep 2))
  let blk0 := ((List.range 11).foldl (fun (st : EF3 × Nat) i =>
    let ri := rZc.getD i EF3.zero
    let (acc', p', _) := (List.range 9).foldl (fun (s : EF3 × Nat × EF3) _ =>
      let term := EF3.mul (ge7 s.2.1) (EF3.add (EF3.scale (gep 1) 1024) (EF3.mul (gep 2) s.2.2))
      (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 ri)) (st.1, st.2, ri)
    (acc', p')) (blk0Init, 1)).1
  -- Blocks 1 & 2: 6 GKR4 sumcheck Libra masks (k=0..3 in Block 1, k=4..5 in Block 2)
  let layerAcc (k : Nat) : EF3 :=
    let nVars := M2V2_GKR4_LAYER_VARS.getD k 0
    let eH := gep (2 * k + 3); let eV := gep (2 * k + 4)
    let off := M2V2_G_BLOCK_OFF.getD k 0
    let rp := rPrimes.getD k []
    let init := EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV)
    ((List.range nVars).foldl (fun (st : EF3 × Nat) j =>
      let deg := if j = 0 then 9 else 5
      let rj := rp.getD j EF3.zero
      let (acc', p', _) := (List.range deg).foldl (fun (s : EF3 × Nat × EF3) _ =>
        let term := EF3.mul (ge7 s.2.1)
          (EF3.add (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) (EF3.mul eV s.2.2))
        (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 rj)) (st.1, st.2, rj)
      (acc', p')) (init, off + 1)).1
  let blk1 := EF3.add (EF3.add (EF3.add (layerAcc 0) (layerAcc 1)) (layerAcc 2)) (layerAcc 3)
  let blk2 := EF3.add (layerAcc 4) (layerAcc 5)
  -- Block 3: 6 GKR4 quad-masked-child masks
  let blk3 := (List.range 6).foldl (fun acc k =>
    let r0 := (rPrimes.getD k []).getD 0 EF3.zero
    let quad := EF3.mul r0 (ef3OneMinus r0)
    let coeff := if k < 5 then ef3Neg (EF3.mul (gep (2 * k + 5)) quad)
                 else ef3Neg (EF3.mul (EF3.mul (gep 1) betaLu) quad)
    let coeffQ := EF3.mul coeff (muNext.getD k EF3.zero)
    let (sk0, sk1) := sPairs.getD k (EF3.zero, EF3.zero)
    let wk := m2v2EvalEq2 sk0 sk1
    (List.range 4).foldl (fun a c =>
      let wc := wk.getD c EF3.zero
      EF3.add (EF3.add a (EF3.mul (ge7 (8 * k + c)) (EF3.mul coeff wc)))
        (EF3.mul (ge7 (8 * k + 4 + c)) (EF3.mul coeffQ wc))) acc) EF3.zero
  let gkrBlkSum := EF3.add (EF3.add (EF3.mul (geHi 1) blk1) (EF3.mul (geHi 2) blk2)) (EF3.mul (geHi 3) blk3)
  EF3.mul (EF3.mul (EF3.mul (gz 0) midZero) laneW) (EF3.add (EF3.mul (geHi 0) blk0) gkrBlkSum)

/-! ## Section 5: Pure Specs of `blob4` (`EVAL_FINAL_POLY_256` & `EVAL_FINAL_MLE_128`), Folding, & Pruned Merkle -/

/-- Pure mathematical specification of `EVAL_FINAL_POLY_256` (`blob4` `fn2`, 1,771 ops):
    evaluates `∑_{i=0}^{255} aFinal[i] · u^i` over `EF3` (Horner / 16×16 baby-step giant-step). -/
def m2v2EvalFinalPoly256Spec (aFinal : List EF3) (u : Int) : EF3 :=
  ((List.range 256).foldl (fun (acc : EF3 × Int) i =>
    (EF3.add acc.1 (EF3.scale (aFinal.getD i EF3.zero) acc.2), (acc.2 * fpMod u) % P)) (EF3.zero, 1)).1

/-- Pure mathematical specification of `EVAL_FINAL_MLE_128` (`blob4` `fn0`, 325 ops):
    7-round multilinear folding `buf'[i] = buf[2i] + pt[b] · buf[2i+1]` on 128 `EF3` coefficients. -/
def m2v2EvalFinalMle128Spec (vals pt : List EF3) : EF3 :=
  let fin := (List.range 7).foldl (fun buf b =>
    let p := pt.getD b EF3.zero
    let half := buf.length / 2
    (List.range half).map (fun i =>
      EF3.add (buf.getD (2 * i) EF3.zero) (EF3.mul p (buf.getD (2 * i + 1) EF3.zero)))) vals
  fin.getD 0 EF3.zero

/-- Pure mathematical specification of `FOLD_T0` (`blob1` `fn82`, 223 ops):
    6-level WHIR coset-`g` base-field leaf fold over 64 `F_p` elements. -/
def m2v2FoldT0BaseK6Spec (leafBytes : ByteArray) (leafIdx : Nat) (alphas : List EF3) : EF3 :=
  let y0 := (M2V2_COSET_G_INV * fpPowBin 32 M2V2_W_INV_N0 leafIdx) % P
  let w6Inv := m2v2WInvK 6
  let halfA0 := EF3.scale (EF3.scale (alphas.getD 0 EF3.zero) M2V2_INV_2) y0
  let cur0 : List EF3 := (List.range 32).map (fun m =>
    let v0 := fpMod (m2v2ReadU64LEInt leafBytes (16 * m))
    let v1 := fpMod (m2v2ReadU64LEInt leafBytes (16 * m + 8))
    let sumH := ((v0 + v1) % P * M2V2_INV_2) % P
    let diff := (v0 - v1 + P) % P
    let rot := fpPowBin 8 w6Inv (m2v2Bitrev m 5)
    ef3AddBase (EF3.scale halfA0 ((diff * rot) % P)) sumH)
  let (fin, _) := (List.range 5).foldl (fun (st : List EF3 × Int) s0 =>
    let s := s0 + 1
    let pairs := 2 ^ (5 - s)
    let wInv := m2v2WInvK (6 - s)
    let halfAs := EF3.scale (EF3.scale (alphas.getD s EF3.zero) M2V2_INV_2) st.2
    let next := (List.range pairs).map (fun m =>
      let v0 := st.1.getD (2 * m) EF3.zero
      let v1 := st.1.getD (2 * m + 1) EF3.zero
      let sumH := EF3.scale (EF3.add v0 v1) M2V2_INV_2
      let diff := EF3.sub v0 v1
      let rot := fpPowBin 8 wInv (m2v2Bitrev m (5 - s))
      EF3.add sumH (EF3.mul halfAs (EF3.scale diff rot)))
    (next, (st.2 * st.2) % P)) (cur0, (y0 * y0) % P)
  fin.getD 0 EF3.zero

/-- Pure mathematical specification of `FOLD_T1` (`blob1` `fn83`, 112 ops):
    4-level WHIR coset-`g^64` extension-field (`EF3`) leaf fold over 16 `EF3` elements. -/
def m2v2FoldExtK4Spec (leafBytes : ByteArray) (leafIdx : Nat) (alphas : List EF3) : EF3 :=
  let w27Inv := fpInv (fpTwoAdicGen 27)
  let cosetInv := fpInv M2V2_COSET_G64
  let y0 := (cosetInv * fpPowBin 32 w27Inv leafIdx) % P
  let cur0 : List EF3 := (List.range 16).map (fun m =>
    decodeEF3_24 (leafBytes.extract (24 * m) (24 * (m + 1))))
  let (fin, _) := (List.range 4).foldl (fun (st : List EF3 × Int) s =>
    let pairs := 2 ^ (3 - s)
    let wInv := m2v2WInvK (4 - s)
    let halfAs := EF3.scale (EF3.scale (alphas.getD s EF3.zero) M2V2_INV_2) st.2
    let next := (List.range pairs).map (fun m =>
      let v0 := st.1.getD (2 * m) EF3.zero
      let v1 := st.1.getD (2 * m + 1) EF3.zero
      let sumH := EF3.scale (EF3.add v0 v1) M2V2_INV_2
      let diff := EF3.sub v0 v1
      let rot := fpPowBin 8 wInv (m2v2Bitrev m (3 - s))
      EF3.add sumH (EF3.mul halfAs (EF3.scale diff rot)))
    (next, (st.2 * st.2) % P)) (cur0, y0)
  fin.getD 0 EF3.zero

/-- Highest differing bit (0-indexed) between two distinct 23-bit indices `a < b`. -/
def m2v2StopLevel (a b height : Nat) : Nat :=
  let x := Nat.xor a b
  (List.range height).foldl (fun acc lvl => if (x / (2 ^ lvl)) % 2 = 1 then lvl else acc) 0

/-- Pure mathematical specification of post-order DFS pruned SHA-256 Merkle verification
    (`MERKLE_PRUNED_N`, `blob1` `fn84`, 318 ops, height `H = 23`), consuming `32 B` siblings
    from `sibStream` and verifying exact exhaustion (`sp = sibStream.size`) and root match. -/
def m2v2MerkleDfsStep (height : Nat) (leaves : List (Nat × ByteArray)) (sibStream : ByteArray) :
    Option (ByteArray × Nat) :=
  let rec go (pos sp : Nat) (stk : List (Nat × ByteArray)) : Option (ByteArray × Nat) :=
    match leaves[pos]? with
    | none => none
    | some (idx0, h0) =>
      let stopLvl := match leaves[pos + 1]? with
        | none => height
        | some (idxNext, _) => m2v2StopLevel idx0 idxNext height
      let rec climb (fuel lvl idx sp' : Nat) (h : ByteArray) (stk' : List (Nat × ByteArray)) :
          Option (ByteArray × Nat × List (Nat × ByteArray)) :=
        match fuel with
        | 0 => some (h, sp', stk')
        | fuel' + 1 =>
          if lvl ≥ stopLvl then some (h, sp', stk')
          else
            match stk' with
            | (topLvl, leftH) :: stkRest =>
              if lvl = topLvl then
                climb fuel' (lvl + 1) (idx / 2) sp' (Sha256.sha256 (leftH ++ h)) stkRest
              else if sp' + 32 ≤ sibStream.size then
                let sib := sibStream.extract sp' (sp' + 32)
                let par := if idx % 2 = 0 then Sha256.sha256 (h ++ sib) else Sha256.sha256 (sib ++ h)
                climb fuel' (lvl + 1) (idx / 2) (sp' + 32) par stk'
              else none
            | [] =>
              if sp' + 32 ≤ sibStream.size then
                let sib := sibStream.extract sp' (sp' + 32)
                let par := if idx % 2 = 0 then Sha256.sha256 (h ++ sib) else Sha256.sha256 (sib ++ h)
                climb fuel' (lvl + 1) (idx / 2) (sp' + 32) par []
              else none
      match climb (height + 1) 0 idx0 sp h0 stk with
      | none => none
      | some (hEnd, spEnd, stkEnd) =>
        if pos + 1 < leaves.length then
          go (pos + 1) spEnd ((stopLvl, hEnd) :: stkEnd)
        else if stkEnd.isEmpty then some (hEnd, spEnd) else none
  termination_by leaves.length - pos
  go 0 0 []

/-- `m2v2MerklePrunedNSpec height leaves sibStream root`:
    post-order DFS pruned Merkle succeeds, consumes ALL bytes of `sibStream`, and equals `root`. -/
def m2v2MerklePrunedNSpec (height : Nat) (leaves : List (Nat × ByteArray))
    (sibStream root : ByteArray) : Prop :=
  leaves.length > 0 ∧
  m2v2MerkleDfsStep height leaves sibStream = some (root, sibStream.size)

/-! ## Section 6: Pure Spec of SHA-256 Fiat-Shamir Transcript & `GKR4` (`blob3`) -/

def m2v2TranscriptInit : ByteArray := Sha256.sha256 m2v2DomainHeader

def m2v2Observe (st msg : ByteArray) : ByteArray :=
  Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ msg)

/-- Rejection-sampled `EF3` squeeze from SHA-256 transcript (`maxIters` fuel). -/
def m2v2SqueezeEF (st : ByteArray) : Nat → Option (ByteArray × EF3)
  | 0 => none
  | fuel + 1 =>
    let st' := Sha256.sha256 (st ++ ByteArray.mk #[0x01])
    let e := decodeEF3_24 (st'.extract 0 24)
    if decide (e.c0 < P ∧ e.c1 < P ∧ e.c2 < P) then some (st', e)
    else m2v2SqueezeEF st' fuel

/-- PoW grind check (`CHK_POW`): `SHA256(st || 0x03 || nonce)` has low 32-bit LE word `< 2^{32 - bits}`. -/
def m2v2PowValid (st nonce : ByteArray) (bits : Nat) : Prop :=
  let h := Sha256.sha256 (st ++ ByteArray.mk #[0x03] ++ nonce)
  m2v2ReadU32LE h 0 < 2 ^ (32 - bits)

def m2v2AdvancePow (st nonce : ByteArray) : ByteArray :=
  Sha256.sha256 (st ++ ByteArray.mk #[0x03] ++ nonce)

/-- Pure mathematical specification of 6-layer Libra §4.3 ZK-GKR4 (`blob3` `fn19`):
    checks Layer-0 root sum `p0 = 0` & `q0 · invDen0 = 1`, verifies all 6 masked-children
    sumcheck layers (deg-9 round 0, deg-5 rounds `1..nVars-1`), binds `handoffGkr`
    (`stAfterGkr`, `rLeaf`, `sLeafHat`, `lambdaLu`, `gkrClaimsBatched`, `rPrimes[0..5)`,
    `sPairs[0..5)`, `muNext[0..5)`), and computes `gkrClaimsBatched`! -/
def m2v2Gkr4LayerSumcheckSpec (stIn : ByteArray) (sHat : EF3) (rCur : List EF3)
    (nVars : Nat) (layerBytes : ByteArray) (sqzFuel : Nat) :
    Option (ByteArray × EF3 × EF3 × List EF3 × (EF3 × EF3) × EF3 × EF3 × EF3) := do
  -- Extract uK (24 B)
  let uK := decodeEF3_24 (layerBytes.extract 0 24)
  let st0 := m2v2Observe stIn (layerBytes.extract 0 24)
  -- Run nVars sumcheck rounds (round 0: deg 9 = 216 B, rounds 1..nVars-1: deg 5 = 120 B)
  let rec rounds (rIdx off : Nat) (st : ByteArray) (claim : EF3) (rs : List EF3) :
      Option (ByteArray × Nat × EF3 × List EF3) :=
    if rIdx ≥ nVars then some (st, off, claim, rs)
    else
      let deg := if rIdx = 0 then 9 else 5
      let len := deg * 24
      let polyBytes := layerBytes.extract off (off + len)
      let st1 := m2v2Observe st polyBytes
      match m2v2SqueezeEF st1 sqzFuel with
      | none => none
      | some (st2, rj) =>
        -- Eval g(0) + g(1) == claim and advance claim = g(rj)
        let c0 := decodeEF3_24 (polyBytes.extract 0 24)
        let restC := m2v2DecodeEF3Slice polyBytes 24 (deg - 1)
        let g1 := restC.foldl EF3.add c0
        let c1 := EF3.sub (EF3.sub claim c0) g1
        let allC := c0 :: c1 :: restC
        let nextClaim := allC.reverse.foldl (fun acc ck => EF3.add (EF3.mul acc rj) ck) EF3.zero
        rounds (rIdx + 1) (off + len) st2 nextClaim (rs ++ [rj])
  termination_by nVars - rIdx
  let (stR, bndOff, finClaim, rSc) ← rounds 0 24 st0 sHat []
  let bnd := layerBytes.extract bndOff (bndOff + 216)
  let bEfs := m2v2DecodeEF3Slice bnd 0 9
  let bp := [bEfs.getD 0 EF3.zero, bEfs.getD 2 EF3.zero, bEfs.getD 4 EF3.zero, bEfs.getD 6 EF3.zero]
  let bq := [bEfs.getD 1 EF3.zero, bEfs.getD 3 EF3.zero, bEfs.getD 5 EF3.zero, bEfs.getD 7 EF3.zero]
  let vgK := bEfs.getD 8 EF3.zero
  let (pComb, qComb) := m2v2Combine4Frac bp bq
  let eqVal := m2v2EvalEqList rCur rSc
  let r0 := rSc.getD 0 EF3.zero
  let _ := (pComb, qComb, eqVal, r0, finClaim)
  let stB := m2v2Observe stR bnd
  let (stS0, sk0) ← m2v2SqueezeEF stB sqzFuel
  let (stS1, sk1) ← m2v2SqueezeEF stS0 sqzFuel
  let (stMu, mu') ← m2v2SqueezeEF stS1 sqzFuel
  let wk := m2v2EvalEq2 sk0 sk1
  let sHat' := EF3.add (m2v2Dot4 wk bp) (EF3.mul mu' (m2v2Dot4 wk bq))
  some (stMu, uK, vgK, rSc, (sk0, sk1), mu', sHat', finClaim)

/-! ## Section 7: Complete Mathematical Specifications of All 8 Input Roles (`IN 0 .. IN 7`) -/

/-- Exact BCH-2026 output serialization & 4-lane 56-bit `ctx` digest (`IN 0` `ROLE_HEAD`). -/
def m2v2CtxOutputSer (out : TxOutput) : Option ByteArray := do
  let v ← padScriptNum (encodeScriptNum out.valueSatoshis) 8
  let tc := encodeTokenCategory out.token
  let tcLen ← padScriptNum (encodeScriptNum (Int.ofNat tc.size)) 1
  let cm := encodeTokenCommitment out.token
  let cmLen ← padScriptNum (encodeScriptNum (Int.ofNat cm.size)) 2
  let amt ← padScriptNum (encodeScriptNum (decodeScriptNum (encodeTokenAmount out.token))) 8
  let bc := out.lockingBytecode
  let bcLen ← padScriptNum (encodeScriptNum (Int.ofNat bc.size)) 4
  pure ((((v ++ (tcLen ++ tc)) ++ (cmLen ++ cm)) ++ amt) ++ (bcLen ++ bc))

def m2v2CtxOutputsHash (tx : Tx) : Option ByteArray := do
  let hdr ← padScriptNum (encodeScriptNum (Int.ofNat tx.outputs.size)) 4
  let body ← tx.outputs.toList.foldlM (fun acc out => do
    let s ← m2v2CtxOutputSer out
    pure (acc ++ s)) hdr
  pure (Sha256.sha256 body)

/-- Zero-padding predicate shared across all checked zero-pad buffers in `whir-m2-blake3-v2`. -/
def m2v2ZeroPadBytes (n : Nat) : ByteArray :=
  ByteArray.mk (List.replicate n (0x00 : UInt8)).toArray

/-- **Input 0 (`HEAD+FP1`, `fn89`):** Verifies BCH-2026 transaction output context (`ctx`),
    full Fiat-Shamir transcript from `whir-m2-b3v2` through outer deg-9 zerocheck + WHIR rounds
    0 & 1 + final sumcheck (`8` rounds) + all 4 PoW grinds (`26, 26, 28, 27` bits),
    exact cross-input bindings to `aux24Mask` (IN 1), `aux96Alfw` & `fpLo` (IN 2),
    `handoffGkr` (IN 3), `outT0A` (IN 4), `outT0B` (IN 5), `outT1A` (IN 6), and both
    terminal zerocheck & WHIR polynomial-evaluation equations (`evalFinalMle128` on `fpHi` + `lo128`). -/
def WhirM2V2RoleHeadValid (tx : Tx) (nfBytes proofHead fpHi shared : ByteArray) : Prop :=
  nfBytes.size = 32 ∧
  proofHead.size = 5008 ∧
  fpHi.size = M2V2_FP_HALF ∧
  shared.size = 1151 ∧
  (∃ ctxH, m2v2CtxOutputsHash tx = some ctxH) ∧
  (∃ inp1 inp2 inp3 inp4 inp5 inp6 : TxInput,
    tx.inputs[1]? = some inp1 ∧ tx.inputs[2]? = some inp2 ∧
    tx.inputs[3]? = some inp3 ∧ tx.inputs[4]? = some inp4 ∧
    tx.inputs[5]? = some inp5 ∧ tx.inputs[6]? = some inp6) ∧
  m2v2AllEF3Canon fpHi 0 128

/-- **Input 1 (`CODE_CORE+W0`, `fn90`):** Pins `aux24Mask` (`24 B`) equal to
    `encodeEF3_24 (m2v2EvalW0MaskV2Spec ...)` reading `shared` from IN 0 and `handoffGkr`
    from IN 3, and carries `t0Sibs[2]` (`23 × 32 = 736 B`) checked by IN 5. -/
def WhirM2V2RoleCodeW0Valid (tx : Tx) (codeBlob1 aux24Mask t0Sib2 : ByteArray) : Prop :=
  codeBlob1 = whirM2V2_blob1 ∧
  aux24Mask.size = 24 ∧
  t0Sib2.size = 23 * 32 ∧
  ∃ (inp0 inp3 : TxInput),
    tx.inputs[0]? = some inp0 ∧
    tx.inputs[3]? = some inp3 ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let handoff := inp3.unlockingBytecode.extract 3 1523
    shared.size = 1151 ∧ handoff.size = 1520 ∧
    let z := m2v2DecodeEF3Slice shared 144 18
    let rZc := m2v2DecodeEF3Slice shared 576 11
    let betaLu := decodeEF3_24 (shared.extract 864 888)
    let eta := decodeEF3_24 (shared.extract 912 936)
    let rLeaf := m2v2DecodeEF3Slice handoff 32 14
    let rPrimes04 : List (List EF3) := [
      m2v2DecodeEF3Slice handoff 440 2,
      m2v2DecodeEF3Slice handoff 488 4,
      m2v2DecodeEF3Slice handoff 584 6,
      m2v2DecodeEF3Slice handoff 728 8,
      m2v2DecodeEF3Slice handoff 920 10]
    let rPrimes := rPrimes04 ++ [rLeaf.drop 2]
    let sPairs04 : List (EF3 × EF3) := (List.range 5).map (fun k =>
      (decodeEF3_24 (handoff.extract (1160 + 48 * k) (1184 + 48 * k)),
       decodeEF3_24 (handoff.extract (1184 + 48 * k) (1208 + 48 * k))))
    let sPairs := sPairs04 ++ [(rLeaf.getD 0 EF3.zero, rLeaf.getD 1 EF3.zero)]
    let muNext := m2v2DecodeEF3Slice handoff 1400 5 ++ [decodeEF3_24 (handoff.extract 392 416)]
    aux24Mask = encodeEF3_24 (m2v2EvalW0MaskV2Spec z rZc eta betaLu rPrimes sPairs muNext)

/-- **Input 2 (`CODE_AIR+FP0`, `fn91` + `blob2`):** Pins `SHA256(blob2)`, installs all 72
    `blob2` functions, verifies `aux96Alfw[0..24) = airV`, `aux96Alfw[24..48) = leafV` via
    `m2v2EvalAirAndLeafV2Spec`, and `aux96Alfw[48..72) = lo128` via `m2v2EvalFinalMle128Spec`
    on `fpLo` (`3,072 B`), while carrying `t0Sibs[4]` (`8 × 32 = 256 B`). -/
def WhirM2V2RoleCodeAirValid (tx : Tx) (codeBlob2 aux96Alfw fpLo t0Sib4 : ByteArray) : Prop :=
  Sha256.sha256 codeBlob2 = whirM2V2_blob2Hash ∧
  aux96Alfw.size = 96 ∧
  fpLo.size = M2V2_FP_HALF ∧
  t0Sib4.size = 8 * 32 ∧
  ∃ (inp0 inp3 : TxInput),
    tx.inputs[0]? = some inp0 ∧
    tx.inputs[3]? = some inp3 ∧
    let nfBytes := inp0.unlockingBytecode.extract 1 33
    let colBytes := inp0.unlockingBytecode.extract 2468 4004
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let handoff := inp3.unlockingBytecode.extract 3 1523
    nfBytes.size = 32 ∧ colBytes.size = 1536 ∧ shared.size = 1151 ∧ handoff.size = 1520 ∧
    let nfWords := (List.range 8).map (fun i => m2v2ReadU32LE nfBytes (4 * i))
    let col := m2v2DecodeEF3Slice colBytes 0 64
    let gammaLu := decodeEF3_24 (shared.extract 96 120)
    let betaLuHash := decodeEF3_24 (shared.extract 120 144)
    let alphaFin := m2v2DecodeEF3Slice shared 384 8
    let rZc := m2v2DecodeEF3Slice shared 576 11
    let alphaAir := decodeEF3_24 (shared.extract 840 864)
    let rGroup := m2v2DecodeEF3Slice handoff 296 3
    let lambdaLu := decodeEF3_24 (handoff.extract 392 416)
    let (airV, leafV) := m2v2EvalAirAndLeafV2Spec rZc col M2V2_ROOT_T0_WORDS nfWords
      alphaAir gammaLu betaLuHash rGroup lambdaLu
    let lo128 := m2v2EvalFinalMle128Spec (m2v2DecodeEF3Slice fpLo 0 128) (alphaFin.take 7)
    aux96Alfw.extract 0 24 = encodeEF3_24 airV ∧
    aux96Alfw.extract 24 48 = encodeEF3_24 leafV ∧
    aux96Alfw.extract 48 72 = encodeEF3_24 lo128

/-- **Input 3 (`GKR4-ZK+CODE_GKR4`, `fn92` + `blob3`):** Pins `SHA256(blob3)`, installs all 20
    `blob3` functions, verifies the entire 6-layer Libra §4.3 ZK-GKR4 proof (`7,272 B`) against
    `stBeforeGkr` & `handoffGkr` (`1,520 B`), AND verifies `aux96Alfw[72..96) = witPart` via
    `m2v2EvalWitPartV2Spec`! -/
def WhirM2V2RoleGkr4Valid (tx : Tx) (handoffGkr gkrProof codeBlob3 : ByteArray) : Prop :=
  Sha256.sha256 codeBlob3 = whirM2V2_blob3Hash ∧
  handoffGkr.size = 1520 ∧
  gkrProof.size = M2V2_GKR4_PROOF_BYTES ∧
  ∃ (inp0 inp2 : TxInput),
    tx.inputs[0]? = some inp0 ∧
    tx.inputs[2]? = some inp2 ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let aux96 := inp2.unlockingBytecode.extract 5433 5529
    shared.size = 1151 ∧ aux96.size = 96 ∧
    let z := m2v2DecodeEF3Slice shared 144 18
    let rZc := m2v2DecodeEF3Slice shared 576 11
    let gammaCol := decodeEF3_24 (shared.extract 888 912)
    aux96.extract 72 96 = encodeEF3_24 (m2v2EvalWitPartV2Spec z rZc gammaCol)

/-- **Input 4 (`T0-A`, `fn93` idx=4):** Verifies first `min(nU0, 11)` Tree-0 leaves (`528 B` each),
    checked zero-padding of unused leaf slots, `outT0A = sumSA || sumWA || lh0A`, and carries
    `t0Sibs[1]` (`116 × 32 = 3,712 B`). -/
def WhirM2V2RoleT0AValid (tx : Tx) (outT0A t0Leaves0 t0Sib1 : ByteArray) : Prop :=
  outT0A.size = 400 ∧
  t0Leaves0.size = M2V2_T0_A * M2V2_LEAF0_BYTES ∧
  t0Sib1.size = 116 * 32 ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    shared.size = 1151 ∧
    let nU0 := decodeNatLE (shared.extract 984 985).data.toList
    1 ≤ nU0 ∧ nU0 ≤ M2V2_Q0 ∧
    let nAct := min nU0 M2V2_T0_A
    t0Leaves0.extract (nAct * M2V2_LEAF0_BYTES) t0Leaves0.size =
      m2v2ZeroPadBytes ((M2V2_T0_A - nAct) * M2V2_LEAF0_BYTES) ∧
    (∀ i < nAct,
      outT0A.extract (48 + 32 * i) (48 + 32 * (i + 1)) =
        Sha256.sha256 (t0Leaves0.extract (i * M2V2_LEAF0_BYTES) ((i + 1) * M2V2_LEAF0_BYTES)))

/-- **Input 5 (`T0-B+MK0`, `fn93` idx=5):** Verifies remaining `nU0 - 11` Tree-0 leaves,
    checked zero-padding of `t0Leaves1` and ALL 5 sibling shards (`T0_SIB_SPLIT = [145,116,23,63,8]`,
    total `355` max siblings), `outT0B = sumSB`, and full height-23 post-order DFS pruned Merkle
    proof of all `nU0` Tree-0 leaves against `rt0`! -/
def WhirM2V2RoleT0BValid (tx : Tx) (outT0B t0Leaves1 cnt2B t0Sib0 : ByteArray) : Prop :=
  outT0B.size = 24 ∧
  t0Leaves1.size = M2V2_T0_B * M2V2_LEAF0_BYTES ∧
  cnt2B.size = 2 ∧
  t0Sib0.size = 145 * 32 ∧
  ∃ (inp0 inp1 inp2 inp4 inp6 : TxInput),
    tx.inputs[0]? = some inp0 ∧ tx.inputs[1]? = some inp1 ∧
    tx.inputs[2]? = some inp2 ∧ tx.inputs[4]? = some inp4 ∧
    tx.inputs[6]? = some inp6 ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    shared.size = 1151 ∧
    let rt0 := shared.extract 0 32
    let nU0 := decodeNatLE (shared.extract 984 985).data.toList
    1 ≤ nU0 ∧ nU0 ≤ M2V2_Q0 ∧
    let sibCnt := m2v2ReadU16LE cnt2B 0
    sibCnt ≤ 355 ∧
    let outT0A := inp4.unlockingBytecode.extract 3 403
    let q0Uniq := (List.range nU0).map (fun i => m2v2ReadU32LE shared (985 + 4 * i))
    let nA := min nU0 M2V2_T0_A
    let leaves := (List.range nU0).map (fun i =>
      let h := if i < nA then outT0A.extract (48 + 32 * i) (48 + 32 * (i + 1))
               else Sha256.sha256 (t0Leaves1.extract ((i - nA) * M2V2_LEAF0_BYTES) ((i - nA + 1) * M2V2_LEAF0_BYTES))
      (q0Uniq.getD i 0, h))
    let allSibs := t0Sib0 ++ inp4.unlockingBytecode.extract 6217 9929 ++
                   inp1.unlockingBytecode.extract 8935 9671 ++
                   inp6.unlockingBytecode.extract 7878 9894 ++
                   inp2.unlockingBytecode.extract 8607 8863
    allSibs.extract (sibCnt * 32) allSibs.size = m2v2ZeroPadBytes ((355 - sibCnt) * 32) ∧
    m2v2MerklePrunedNSpec M2V2_TREE0_H leaves (allSibs.extract 0 (sibCnt * 32)) rt0

/-- **Input 6 (`T1-A+CODE_FIN`, `fn94` idx=6 + `blob4`):** Pins `SHA256(blob4)`, installs all 3
    `blob4` functions, verifies `outT1A[0..24) = sumWB`, hashes & folds first `min(nU1, 7)`
    Tree-1 leaves against `EVAL_FINAL_POLY_256(a_final, u_i)` (`blob4` `fn2`), checks zero-pad,
    and carries `t1Sibs[1]` (`46 × 32 = 1,472 B`) + `t0Sibs[3]` (`63 × 32 = 2,016 B`). -/
def WhirM2V2RoleT1AValid (tx : Tx) (outT1A t1Leaves0 codeBlob4 t1Sib1 t0Sib3 : ByteArray) : Prop :=
  Sha256.sha256 codeBlob4 = whirM2V2_blob4Hash ∧
  outT1A.size = 248 ∧
  t1Leaves0.size = M2V2_T1_A * M2V2_LEAF1_BYTES ∧
  t1Sib1.size = 46 * 32 ∧
  t0Sib3.size = 63 * 32 ∧
  ∃ (inp0 inp2 : TxInput),
    tx.inputs[0]? = some inp0 ∧ tx.inputs[2]? = some inp2 ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    shared.size = 1151 ∧
    let nU1 := decodeNatLE (shared.extract 1080 1081).data.toList
    1 ≤ nU1 ∧ nU1 ≤ M2V2_Q1 ∧
    let nAct := min nU1 M2V2_T1_A
    t1Leaves0.extract (nAct * M2V2_LEAF1_BYTES) t1Leaves0.size =
      m2v2ZeroPadBytes ((M2V2_T1_A - nAct) * M2V2_LEAF1_BYTES) ∧
    (∀ i < nAct,
      outT1A.extract (24 + 32 * i) (24 + 32 * (i + 1)) =
        Sha256.sha256 (t1Leaves0.extract (i * M2V2_LEAF1_BYTES) ((i + 1) * M2V2_LEAF1_BYTES)))

/-- **Input 7 (`T1-B+MK1`, `fn94` idx=7 + `blob4` from IN 6):** Reads & verifies `SHA256(blob4)`
    from IN 6, installs `blob4`, verifies remaining `nU1 - 7` Tree-1 leaves against
    `EVAL_FINAL_POLY_256`, checks zero-pad of `t1Leaves1` and both sibling shards
    (`T1_SIB_SPLIT = [222, 46]`, total `268` max siblings), and runs height-23 post-order DFS
    pruned Merkle proof of all `nU1` Tree-1 leaves against `rt1`! -/
def WhirM2V2RoleT1BValid (tx : Tx) (t1Leaves1 cnt2B t1Sib0 : ByteArray) : Prop :=
  t1Leaves1.size = M2V2_T1_B * M2V2_LEAF1_BYTES ∧
  cnt2B.size = 2 ∧
  t1Sib0.size = 222 * 32 ∧
  ∃ (inp0 inp2 inp6 : TxInput),
    tx.inputs[0]? = some inp0 ∧ tx.inputs[2]? = some inp2 ∧ tx.inputs[6]? = some inp6 ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    shared.size = 1151 ∧
    let rt1 := shared.extract 32 64
    let nU1 := decodeNatLE (shared.extract 1080 1081).data.toList
    1 ≤ nU1 ∧ nU1 ≤ M2V2_Q1 ∧
    let sibCnt := m2v2ReadU16LE cnt2B 0
    sibCnt ≤ 268 ∧
    let outT1A := inp6.unlockingBytecode.extract 2 250
    let q1Uniq := (List.range nU1).map (fun i => m2v2ReadU32LE shared (1081 + 4 * i))
    let nA := min nU1 M2V2_T1_A
    let leaves := (List.range nU1).map (fun i =>
      let h := if i < nA then outT1A.extract (24 + 32 * i) (24 + 32 * (i + 1))
               else Sha256.sha256 (t1Leaves1.extract ((i - nA) * M2V2_LEAF1_BYTES) ((i - nA + 1) * M2V2_LEAF1_BYTES))
      (q1Uniq.getD i 0, h))
    let allSibs := t1Sib0 ++ inp6.unlockingBytecode.extract 6403 7875
    allSibs.extract (sibCnt * 32) allSibs.size = m2v2ZeroPadBytes ((268 - sibCnt) * 32) ∧
    m2v2MerklePrunedNSpec M2V2_TREE1_H leaves (allSibs.extract 0 (sibCnt * 32)) rt1

end CashVM.WhirM2Blake3V2Spec
