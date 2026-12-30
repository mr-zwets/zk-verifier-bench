/-!
# CashVM.Sha256

Pure Lean 4 implementation of SHA-256 (FIPS 180-4) and Bitcoin double-SHA256
(`OP_SHA256`, `OP_HASH256`).

Written using purely structural/recursive functions over `Array` / `List` so
that official NIST test vectors verify directly inside the Lean 4 kernel via
`decide` (zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`).
-/

namespace CashVM

namespace Sha256

def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def hInit : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] def maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def bigSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] def bigSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] def smallSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] def smallSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def readUInt32BEArr (bs : Array UInt8) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0).toUInt32
  let b1 := (bs.getD (off + 1) 0).toUInt32
  let b2 := (bs.getD (off + 2) 0).toUInt32
  let b3 := (bs.getD (off + 3) 0).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def uint32ToBytesBE (w : UInt32) : List UInt8 :=
  [ ((w >>> 24) &&& 0xff).toUInt8,
    ((w >>> 16) &&& 0xff).toUInt8,
    ((w >>> 8) &&& 0xff).toUInt8,
    (w &&& 0xff).toUInt8 ]

def uint64ToBytesBE (w : UInt64) : List UInt8 :=
  [ ((w >>> 56) &&& 0xff).toUInt8,
    ((w >>> 48) &&& 0xff).toUInt8,
    ((w >>> 40) &&& 0xff).toUInt8,
    ((w >>> 32) &&& 0xff).toUInt8,
    ((w >>> 24) &&& 0xff).toUInt8,
    ((w >>> 16) &&& 0xff).toUInt8,
    ((w >>> 8) &&& 0xff).toUInt8,
    (w &&& 0xff).toUInt8 ]

def padBytes (msg : Array UInt8) : Array UInt8 :=
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let withOne := msg.push 0x80
  let rem := withOne.size % 64
  let zeros := if rem ≤ 56 then 56 - rem else 64 + 56 - rem
  let padded := withOne ++ (List.replicate zeros (0x00 : UInt8)).toArray
  padded ++ (uint64ToBytesBE bitLen).toArray

def buildSchedule (padded : Array UInt8) (blockOff : Nat) : Array UInt32 :=
  let w16 := (List.range 16).foldl
    (fun acc i => acc.push (readUInt32BEArr padded (blockOff + i * 4))) #[]
  (List.range 48).foldl
    (fun w k =>
      let i := k + 16
      let s0 := smallSigma0 (w.getD (i - 15) 0)
      let s1 := smallSigma1 (w.getD (i - 2) 0)
      w.push (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1))
    w16

structure WorkState where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def compressBlock (st : Array UInt32) (padded : Array UInt8) (blockOff : Nat) : Array UInt32 :=
  let w := buildSchedule padded blockOff
  let init : WorkState := {
    a := st.getD 0 0, b := st.getD 1 0, c := st.getD 2 0, d := st.getD 3 0,
    e := st.getD 4 0, f := st.getD 5 0, g := st.getD 6 0, h := st.getD 7 0
  }
  let fin := (List.range 64).foldl
    (fun s i =>
      let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + kTable.getD i 0 + w.getD i 0
      let t2 := bigSigma0 s.a + maj s.a s.b s.c
      { a := t1 + t2, b := s.a, c := s.b, d := s.c,
        e := s.d + t1, f := s.e, g := s.f, h := s.g })
    init
  #[ st.getD 0 0 + fin.a, st.getD 1 0 + fin.b, st.getD 2 0 + fin.c, st.getD 3 0 + fin.d,
     st.getD 4 0 + fin.e, st.getD 5 0 + fin.f, st.getD 6 0 + fin.g, st.getD 7 0 + fin.h ]

def sha256Arr (msg : Array UInt8) : Array UInt8 :=
  let padded := padBytes msg
  let numBlocks := padded.size / 64
  let h := (List.range numBlocks).foldl
    (fun acc b => compressBlock acc padded (b * 64))
    hInit
  let outList := (List.range 8).foldl
    (fun acc i => acc ++ uint32ToBytesBE (h.getD i 0))
    []
  outList.toArray

def sha256 (msg : ByteArray) : ByteArray :=
  ByteArray.mk (sha256Arr msg.data)

def hash256 (msg : ByteArray) : ByteArray :=
  sha256 (sha256 msg)

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

def toHexList (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun (b : UInt8) => [hexDigit (b >>> 4), hexDigit (b &&& 0x0f)])

def toHex (bs : ByteArray) : String :=
  toHexList bs.data.toList

/-! ## Kernel-Verified NIST FIPS 180-4 Test Vectors (pure kernel reduction, zero axioms!) -/

set_option maxRecDepth 100000 in
theorem sha256_empty_nist :
    toHex (sha256 (ByteArray.mk #[])) =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  decide

set_option maxRecDepth 100000 in
theorem sha256_abc_nist :
    toHex (sha256 (ByteArray.mk #[0x61, 0x62, 0x63])) =
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  decide

set_option maxRecDepth 100000 in
theorem sha256_448bit_nist :
    toHex (sha256 (ByteArray.mk ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toList.map fun c => UInt8.ofNat c.toNat).toArray)) =
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  decide

set_option maxRecDepth 100000 in
theorem hash256_abc_nist :
    toHex (hash256 (ByteArray.mk #[0x61, 0x62, 0x63])) =
      "4f8b42c22dd3729b519ba6f68d2da7cc5b2d606d05daed5ad5128cc03e6c6358" := by
  decide

end Sha256

end CashVM
