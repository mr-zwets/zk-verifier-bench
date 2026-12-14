import CashVM.Types

/-!
# CashVM.Opcodes

Complete BCH 2026 (`BCH_2026_05`) verifier opcode AST and lossless bytecode
decoder / encoder matching `@bitauth/libauth`.
-/

namespace CashVM

/-- Push encoding tag (preserved for lossless re-encoding in `OP_ACTIVEBYTECODE`). -/
inductive PushKind where
  | op0
  | direct (len : UInt8)
  | pushData1
  | pushData2
  | pushData4
  deriving DecidableEq, Repr

/-- Full BCH 2026 verifier instruction AST. -/
inductive Opcode where
  -- Data pushes & small integers
  | push (kind : PushKind) (data : ByteArray)
  | op1Negate
  | opSmallInt (n : Nat) -- OP_1..OP_16 (n ∈ 1..16)
  -- Control flow & loops (BCH 2026)
  | opNop
  | opIf
  | opNotIf
  | opBegin
  | opUntil
  | opElse
  | opEndIf
  | opVerify
  | opReturn
  -- Stack operations
  | opToAltStack
  | opFromAltStack
  | op2Drop
  | op2Dup
  | op3Dup
  | op2Over
  | op2Rot
  | op2Swap
  | opIfDup
  | opDepth
  | opDrop
  | opDup
  | opNip
  | opOver
  | opPick
  | opRoll
  | opRot
  | opSwap
  | opTuck
  -- Byte / splice operations
  | opCat
  | opSplit
  | opNum2Bin
  | opBin2Num
  | opSize
  | opReverseBytes
  -- Bitwise & BCH 2026 shifts
  | opInvert
  | opAnd
  | opOr
  | opXor
  | opEqual
  | opEqualVerify
  | opLShiftNum
  | opRShiftNum
  | opLShiftBin
  | opRShiftBin
  -- Functions (CHIP-2025-05)
  | opDefine
  | opInvoke
  -- Arithmetic
  | op1Add
  | op1Sub
  | opNegate
  | opAbs
  | opNot
  | op0NotEqual
  | opAdd
  | opSub
  | opMul
  | opDiv
  | opMod
  | opBoolAnd
  | opBoolOr
  | opNumEqual
  | opNumEqualVerify
  | opNumNotEqual
  | opLessThan
  | opGreaterThan
  | opLessThanOrEqual
  | opGreaterThanOrEqual
  | opMin
  | opMax
  | opWithin
  -- Crypto & code separator
  | opSha256
  | opHash256
  | opCodeSeparator
  -- Native introspection (CHIP-2021-02 & CHIP-2022-02)
  | opInputIndex
  | opActiveBytecode
  | opTxVersion
  | opTxInputCount
  | opTxOutputCount
  | opTxLocktime
  | opUtxoValue
  | opUtxoBytecode
  | opOutpointTxHash
  | opOutpointIndex
  | opInputBytecode
  | opInputSequenceNumber
  | opOutputValue
  | opOutputBytecode
  | opUtxoTokenCategory
  | opUtxoTokenCommitment
  | opUtxoTokenAmount
  | opOutputTokenCategory
  | opOutputTokenCommitment
  | opOutputTokenAmount
  -- Unhandled / unknown opcode byte
  | opUnknown (byte : UInt8)
  deriving Repr

/-- Whether an opcode is a push operation (`0x00 .. 0x60` excluding `OP_RESERVED` 0x50). -/
def Opcode.isPush : Opcode → Bool
  | .push _ _ => true
  | .op1Negate => true
  | .opSmallInt _ => true
  | _ => false

/-- Slice `bs[start .. start + len)` using pure `Array.extract` (kernel-reducible). -/
def byteSlice (bs : ByteArray) (start len : Nat) : ByteArray :=
  ByteArray.mk (bs.data.extract start (start + len))

/-- Read byte `i` of a `ByteArray` using pure `Array.getD` (kernel-reducible). -/
@[inline] def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  bs.data.getD i 0

/-- Decode a single instruction starting at byte offset `pos`. Returns `(opcode, nextPos)`. -/
def decodeOne (bs : ByteArray) (pos : Nat) : Option (Opcode × Nat) :=
  if pos ≥ bs.data.size then
    none
  else
    let b := byteAt bs pos
    let n := b.toNat
    if n == 0 then
      some (.push .op0 ByteArray.empty, pos + 1)
    else if n ≤ 75 then
      if pos + 1 + n ≤ bs.data.size then
        some (.push (.direct b) (byteSlice bs (pos + 1) n), pos + 1 + n)
      else
        none
    else if n == 76 then -- OP_PUSHDATA1
      if pos + 2 ≤ bs.data.size then
        let len := (byteAt bs (pos + 1)).toNat
        if pos + 2 + len ≤ bs.data.size then
          some (.push .pushData1 (byteSlice bs (pos + 2) len), pos + 2 + len)
        else none
      else none
    else if n == 77 then -- OP_PUSHDATA2
      if pos + 3 ≤ bs.data.size then
        let len := (byteAt bs (pos + 1)).toNat + 256 * (byteAt bs (pos + 2)).toNat
        if pos + 3 + len ≤ bs.data.size then
          some (.push .pushData2 (byteSlice bs (pos + 3) len), pos + 3 + len)
        else none
      else none
    else if n == 78 then -- OP_PUSHDATA4
      if pos + 5 ≤ bs.data.size then
        let len := (byteAt bs (pos + 1)).toNat
          + 256 * (byteAt bs (pos + 2)).toNat
          + 65536 * (byteAt bs (pos + 3)).toNat
          + 16777216 * (byteAt bs (pos + 4)).toNat
        if pos + 5 + len ≤ bs.data.size then
          some (.push .pushData4 (byteSlice bs (pos + 5) len), pos + 5 + len)
        else none
      else none
    else
      let op : Opcode :=
        match n with
        | 79 => .op1Negate
        | 81 => .opSmallInt 1
        | 82 => .opSmallInt 2
        | 83 => .opSmallInt 3
        | 84 => .opSmallInt 4
        | 85 => .opSmallInt 5
        | 86 => .opSmallInt 6
        | 87 => .opSmallInt 7
        | 88 => .opSmallInt 8
        | 89 => .opSmallInt 9
        | 90 => .opSmallInt 10
        | 91 => .opSmallInt 11
        | 92 => .opSmallInt 12
        | 93 => .opSmallInt 13
        | 94 => .opSmallInt 14
        | 95 => .opSmallInt 15
        | 96 => .opSmallInt 16
        | 97 => .opNop
        | 99 => .opIf
        | 100 => .opNotIf
        | 101 => .opBegin
        | 102 => .opUntil
        | 103 => .opElse
        | 104 => .opEndIf
        | 105 => .opVerify
        | 106 => .opReturn
        | 107 => .opToAltStack
        | 108 => .opFromAltStack
        | 109 => .op2Drop
        | 110 => .op2Dup
        | 111 => .op3Dup
        | 112 => .op2Over
        | 113 => .op2Rot
        | 114 => .op2Swap
        | 115 => .opIfDup
        | 116 => .opDepth
        | 117 => .opDrop
        | 118 => .opDup
        | 119 => .opNip
        | 120 => .opOver
        | 121 => .opPick
        | 122 => .opRoll
        | 123 => .opRot
        | 124 => .opSwap
        | 125 => .opTuck
        | 126 => .opCat
        | 127 => .opSplit
        | 128 => .opNum2Bin
        | 129 => .opBin2Num
        | 130 => .opSize
        | 131 => .opInvert
        | 132 => .opAnd
        | 133 => .opOr
        | 134 => .opXor
        | 135 => .opEqual
        | 136 => .opEqualVerify
        | 137 => .opDefine
        | 138 => .opInvoke
        | 139 => .op1Add
        | 140 => .op1Sub
        | 141 => .opLShiftNum
        | 142 => .opRShiftNum
        | 143 => .opNegate
        | 144 => .opAbs
        | 145 => .opNot
        | 146 => .op0NotEqual
        | 147 => .opAdd
        | 148 => .opSub
        | 149 => .opMul
        | 150 => .opDiv
        | 151 => .opMod
        | 152 => .opLShiftBin
        | 153 => .opRShiftBin
        | 154 => .opBoolAnd
        | 155 => .opBoolOr
        | 156 => .opNumEqual
        | 157 => .opNumEqualVerify
        | 158 => .opNumNotEqual
        | 159 => .opLessThan
        | 160 => .opGreaterThan
        | 161 => .opLessThanOrEqual
        | 162 => .opGreaterThanOrEqual
        | 163 => .opMin
        | 164 => .opMax
        | 165 => .opWithin
        | 168 => .opSha256
        | 170 => .opHash256
        | 171 => .opCodeSeparator
        | 188 => .opReverseBytes
        | 192 => .opInputIndex
        | 193 => .opActiveBytecode
        | 194 => .opTxVersion
        | 195 => .opTxInputCount
        | 196 => .opTxOutputCount
        | 197 => .opTxLocktime
        | 198 => .opUtxoValue
        | 199 => .opUtxoBytecode
        | 200 => .opOutpointTxHash
        | 201 => .opOutpointIndex
        | 202 => .opInputBytecode
        | 203 => .opInputSequenceNumber
        | 204 => .opOutputValue
        | 205 => .opOutputBytecode
        | 206 => .opUtxoTokenCategory
        | 207 => .opUtxoTokenCommitment
        | 208 => .opUtxoTokenAmount
        | 209 => .opOutputTokenCategory
        | 210 => .opOutputTokenCommitment
        | 211 => .opOutputTokenAmount
        | _ => .opUnknown b
      some (op, pos + 1)

/-- Decode a full BCH bytecode buffer into an instruction array (returns `none` on truncated push). -/
def decodeBytecode (bs : ByteArray) : Option (Array Opcode) :=
  let rec go (pos : Nat) (acc : Array Opcode) (fuel : Nat) : Option (Array Opcode) :=
    if pos == bs.data.size then
      some acc
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match decodeOne bs pos with
        | none => none
        | some (op, nextPos) =>
          if nextPos ≤ pos then none
          else go nextPos (acc.push op) fuel'
  go 0 #[] (bs.data.size + 1)

/-- Encode a single `Opcode` back into bytes (used by `OP_ACTIVEBYTECODE` and script builders). -/
def encodeOpcode (op : Opcode) : ByteArray :=
  match op with
  | .push .op0 _ => ByteArray.mk #[0x00]
  | .push (.direct _) data => (ByteArray.mk #[UInt8.ofNat data.size]) ++ data
  | .push .pushData1 data => (ByteArray.mk #[0x4c, UInt8.ofNat data.size]) ++ data
  | .push .pushData2 data =>
    let len := data.size
    (ByteArray.mk #[0x4d, UInt8.ofNat (len % 256), UInt8.ofNat ((len / 256) % 256)]) ++ data
  | .push .pushData4 data =>
    let len := data.size
    (ByteArray.mk #[
      0x4e,
      UInt8.ofNat (len % 256),
      UInt8.ofNat ((len / 256) % 256),
      UInt8.ofNat ((len / 65536) % 256),
      UInt8.ofNat ((len / 16777216) % 256)
    ]) ++ data
  | .op1Negate => ByteArray.mk #[79]
  | .opSmallInt n => ByteArray.mk #[UInt8.ofNat (80 + n)]
  | .opNop => ByteArray.mk #[97]
  | .opIf => ByteArray.mk #[99]
  | .opNotIf => ByteArray.mk #[100]
  | .opBegin => ByteArray.mk #[101]
  | .opUntil => ByteArray.mk #[102]
  | .opElse => ByteArray.mk #[103]
  | .opEndIf => ByteArray.mk #[104]
  | .opVerify => ByteArray.mk #[105]
  | .opReturn => ByteArray.mk #[106]
  | .opToAltStack => ByteArray.mk #[107]
  | .opFromAltStack => ByteArray.mk #[108]
  | .op2Drop => ByteArray.mk #[109]
  | .op2Dup => ByteArray.mk #[110]
  | .op3Dup => ByteArray.mk #[111]
  | .op2Over => ByteArray.mk #[112]
  | .op2Rot => ByteArray.mk #[113]
  | .op2Swap => ByteArray.mk #[114]
  | .opIfDup => ByteArray.mk #[115]
  | .opDepth => ByteArray.mk #[116]
  | .opDrop => ByteArray.mk #[117]
  | .opDup => ByteArray.mk #[118]
  | .opNip => ByteArray.mk #[119]
  | .opOver => ByteArray.mk #[120]
  | .opPick => ByteArray.mk #[121]
  | .opRoll => ByteArray.mk #[122]
  | .opRot => ByteArray.mk #[123]
  | .opSwap => ByteArray.mk #[124]
  | .opTuck => ByteArray.mk #[125]
  | .opCat => ByteArray.mk #[126]
  | .opSplit => ByteArray.mk #[127]
  | .opNum2Bin => ByteArray.mk #[128]
  | .opBin2Num => ByteArray.mk #[129]
  | .opSize => ByteArray.mk #[130]
  | .opInvert => ByteArray.mk #[131]
  | .opAnd => ByteArray.mk #[132]
  | .opOr => ByteArray.mk #[133]
  | .opXor => ByteArray.mk #[134]
  | .opEqual => ByteArray.mk #[135]
  | .opEqualVerify => ByteArray.mk #[136]
  | .opDefine => ByteArray.mk #[137]
  | .opInvoke => ByteArray.mk #[138]
  | .op1Add => ByteArray.mk #[139]
  | .op1Sub => ByteArray.mk #[140]
  | .opLShiftNum => ByteArray.mk #[141]
  | .opRShiftNum => ByteArray.mk #[142]
  | .opNegate => ByteArray.mk #[143]
  | .opAbs => ByteArray.mk #[144]
  | .opNot => ByteArray.mk #[145]
  | .op0NotEqual => ByteArray.mk #[146]
  | .opAdd => ByteArray.mk #[147]
  | .opSub => ByteArray.mk #[148]
  | .opMul => ByteArray.mk #[149]
  | .opDiv => ByteArray.mk #[150]
  | .opMod => ByteArray.mk #[151]
  | .opLShiftBin => ByteArray.mk #[152]
  | .opRShiftBin => ByteArray.mk #[153]
  | .opBoolAnd => ByteArray.mk #[154]
  | .opBoolOr => ByteArray.mk #[155]
  | .opNumEqual => ByteArray.mk #[156]
  | .opNumEqualVerify => ByteArray.mk #[157]
  | .opNumNotEqual => ByteArray.mk #[158]
  | .opLessThan => ByteArray.mk #[159]
  | .opGreaterThan => ByteArray.mk #[160]
  | .opLessThanOrEqual => ByteArray.mk #[161]
  | .opGreaterThanOrEqual => ByteArray.mk #[162]
  | .opMin => ByteArray.mk #[163]
  | .opMax => ByteArray.mk #[164]
  | .opWithin => ByteArray.mk #[165]
  | .opSha256 => ByteArray.mk #[168]
  | .opHash256 => ByteArray.mk #[170]
  | .opCodeSeparator => ByteArray.mk #[171]
  | .opReverseBytes => ByteArray.mk #[188]
  | .opInputIndex => ByteArray.mk #[192]
  | .opActiveBytecode => ByteArray.mk #[193]
  | .opTxVersion => ByteArray.mk #[194]
  | .opTxInputCount => ByteArray.mk #[195]
  | .opTxOutputCount => ByteArray.mk #[196]
  | .opTxLocktime => ByteArray.mk #[197]
  | .opUtxoValue => ByteArray.mk #[198]
  | .opUtxoBytecode => ByteArray.mk #[199]
  | .opOutpointTxHash => ByteArray.mk #[200]
  | .opOutpointIndex => ByteArray.mk #[201]
  | .opInputBytecode => ByteArray.mk #[202]
  | .opInputSequenceNumber => ByteArray.mk #[203]
  | .opOutputValue => ByteArray.mk #[204]
  | .opOutputBytecode => ByteArray.mk #[205]
  | .opUtxoTokenCategory => ByteArray.mk #[206]
  | .opUtxoTokenCommitment => ByteArray.mk #[207]
  | .opUtxoTokenAmount => ByteArray.mk #[208]
  | .opOutputTokenCategory => ByteArray.mk #[209]
  | .opOutputTokenCommitment => ByteArray.mk #[210]
  | .opOutputTokenAmount => ByteArray.mk #[211]
  | .opUnknown b => ByteArray.mk #[b]

/-- Encode an array of opcodes into raw bytecode. -/
def encodeBytecode (ops : Array Opcode) : ByteArray :=
  ops.foldl (fun acc op => acc ++ encodeOpcode op) ByteArray.empty

/-- Construct the canonical minimal data-push opcode for arbitrary bytes. -/
def pushBytesOp (data : ByteArray) : Opcode :=
  let n := data.data.size
  if n == 0 then .push .op0 ByteArray.empty
  else if n == 1 then
    let b := data.data.getD 0 0
    if b == 0x81 then .op1Negate
    else if b ≥ 1 && b ≤ 16 then .opSmallInt b.toNat
    else .push (.direct 1) data
  else if n ≤ 75 then .push (.direct (UInt8.ofNat n)) data
  else if n ≤ 255 then .push .pushData1 data
  else if n ≤ 65535 then .push .pushData2 data
  else .push .pushData4 data

/-- Check whether a push instruction is minimally encoded (BCH MINIMALDATA). -/
def isMinimalPush : PushKind → ByteArray → Bool
  | .op0, data => data.data.size == 0
  | .direct n, data =>
    if data.data.size == 0 then false
    else if data.data.size == 1 then
      let b := data.data.getD 0 0
      b != 0x81 && !(b ≥ 1 && b ≤ 16)
    else data.data.size == n.toNat
  | .pushData1, data => data.data.size > 75 && data.data.size ≤ 255
  | .pushData2, data => data.data.size > 255 && data.data.size ≤ 65535
  | .pushData4, data => data.data.size > 65535

end CashVM
