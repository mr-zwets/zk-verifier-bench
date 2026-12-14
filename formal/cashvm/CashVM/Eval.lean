import CashVM.ScriptNum
import CashVM.Sha256
import CashVM.Types
import CashVM.Opcodes

/-!
# CashVM.Eval

Executable fuel-bounded BCH 2026 (`BCH_2026_05`) CashVM evaluator and
transaction-level acceptance predicate `AcceptsTx`.

Stack representation uses `List ByteArray` with **head = top of stack** so that
symbolic execution and algebraic verification theorems reduce directly in the
Lean 4 kernel.
-/

namespace CashVM

/-- Control stack entry: conditional branch, `OP_BEGIN..OP_UNTIL` loop, or `OP_INVOKE` call frame. -/
inductive ControlEntry where
  | cond (active : Bool)
  | loop (startIp : Nat) (inactive : Bool)
  | callFrame (savedOps : Array Opcode) (savedIp : Nat) (savedCodeSep : Nat)
  deriving Repr

/-- Execution state of a single CashVM input script. -/
structure VmState where
  ops : Array Opcode := #[]
  ip : Nat := 0
  codeSep : Nat := 0
  stack : List ByteArray := []
  altStack : List ByteArray := []
  controlStack : List ControlEntry := []
  fnTable : List (ByteArray × ByteArray) := []
  tx : Tx := {}
  inputIndex : Nat := 0
  cfg : VmConfig := VmConfig.bch2026
  error : Option VmError := none
  deriving Repr

/-- Whether execution is currently in an active branch (no `cond false` on `controlStack`). -/
def executionIsActive : List ControlEntry → Bool
  | [] => true
  | .cond false :: _ => false
  | _ :: rest => executionIsActive rest

/-- Lookup a function body by identifier in the function table. -/
def fnLookup (tbl : List (ByteArray × ByteArray)) (key : ByteArray) : Option ByteArray :=
  match tbl with
  | [] => none
  | (k, v) :: rest => if k == key then some v else fnLookup rest key

/-- Reverse a `ByteArray`. -/
def reverseBytes (bs : ByteArray) : ByteArray := Id.run do
  let n := bs.size
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (bs.get! (n - 1 - i))
  return out

/-- Bytewise binary operation on equal-length `ByteArray`s. -/
def zipBytes (f : UInt8 → UInt8 → UInt8) (a b : ByteArray) : Option ByteArray :=
  if a.size != b.size then none
  else
    some <| Id.run do
      let mut out := ByteArray.emptyWithCapacity a.size
      for i in [:a.size] do
        out := out.push (f (a.get! i) (b.get! i))
      return out

/-- Bytewise invert (`OP_INVERT`). -/
def invertBytes (a : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity a.size
  for i in [:a.size] do
    out := out.push (a.get! i ^^^ 0xff)
  return out

/-- Fixed-length logical left shift of a `ByteArray` (`OP_LSHIFTBIN`), matching libauth. -/
def binaryShiftLeft (src : ByteArray) (bitCount : Nat) : ByteArray :=
  if bitCount == 0 || src.size == 0 then src
  else Id.run do
    let len := src.size
    let byteShift := bitCount / 8
    let bitShift := bitCount % 8
    let mut dst := Array.replicate len (0 : UInt8)
    if byteShift < len then
      for i in [:len - byteShift] do
        dst := dst.set! i (src.get! (i + byteShift))
    if bitShift != 0 then
      let bs8 : UInt8 := UInt8.ofNat bitShift
      let rs8 : UInt8 := UInt8.ofNat (8 - bitShift)
      let mut carry : UInt8 := 0
      for idx in [:len] do
        let i := len - 1 - idx
        let v := dst.getD i 0
        dst := dst.set! i ((v <<< bs8) ||| carry)
        carry := v >>> rs8
    return ByteArray.mk dst

/-- Fixed-length logical right shift of a `ByteArray` (`OP_RSHIFTBIN`), matching libauth. -/
def binaryShiftRight (src : ByteArray) (bitCount : Nat) : ByteArray :=
  if bitCount == 0 || src.size == 0 then src
  else Id.run do
    let len := src.size
    let byteShift := bitCount / 8
    let bitShift := bitCount % 8
    let mut dst := Array.replicate len (0 : UInt8)
    if byteShift < len then
      for i in [:len - byteShift] do
        dst := dst.set! (i + byteShift) (src.get! i)
    if bitShift != 0 then
      let bs8 : UInt8 := UInt8.ofNat bitShift
      let ls8 : UInt8 := UInt8.ofNat (8 - bitShift)
      let mut carry : UInt8 := 0
      for i in [:len] do
        let v := dst.getD i 0
        dst := dst.set! i ((v >>> bs8) ||| carry)
        carry := v <<< ls8
    return ByteArray.mk dst

/-- Remove the `d`-th element (0 = head) from a list, returning `(elem, rest)`. -/
def removeAt : Nat → List α → Option (α × List α)
  | _, [] => none
  | 0, x :: xs => some (x, xs)
  | n + 1, x :: xs =>
    match removeAt n xs with
    | none => none
    | some (y, ys) => some (y, x :: ys)

/-- Check `maxStackItemLength` when pushing an item (0 = unbounded). -/
@[inline] def checkItemLen (cfg : VmConfig) (bs : ByteArray) : Option VmError :=
  if cfg.maxStackItemLength != 0 && bs.data.size > cfg.maxStackItemLength then
    some .exceededMaxStackItemLength
  else none

/-- Decode a VM number from a stack item according to `cfg`. -/
def decodeNum (cfg : VmConfig) (bs : ByteArray) (requireMinimal : Bool := cfg.requireMinimalEncoding)
    (maxLen : Nat := cfg.maxVmNumberLength) : Except VmError Int :=
  if maxLen != 0 && bs.data.size > maxLen then
    .error .numberOutOfRange
  else if requireMinimal && !isMinimal bs then
    .error .nonMinimalNumber
  else
    .ok (decodeScriptNum bs)

/-- Encode a VM number and check `maxVmNumberLength` (and `maxStackItemLength`). -/
def encodeNumChecked (cfg : VmConfig) (z : Int) (maxLen : Nat := cfg.maxVmNumberLength) : Except VmError ByteArray :=
  let bs := encodeScriptNum z
  if maxLen != 0 && bs.data.size > maxLen then
    .error .numberOutOfRange
  else if cfg.maxStackItemLength != 0 && bs.data.size > cfg.maxStackItemLength then
    .error .exceededMaxStackItemLength
  else
    .ok bs

/-- Helper to fail a state. -/
@[inline] def fail (st : VmState) (err : VmError) : VmState :=
  { st with error := some err }

/-- Helper to advance IP with a new stack (checking item size of newly pushed top). -/
@[inline] def pushChecked (st : VmState) (item : ByteArray) (rest : List ByteArray) : VmState :=
  match checkItemLen st.cfg item with
  | some err => fail st err
  | none => { st with stack := item :: rest, ip := st.ip + 1 }

/-- Helper for unary numeric op. -/
def unaryNumOp (st : VmState) (f : Int → Int) : VmState :=
  match st.stack with
  | [] => fail st .stackUnderflow
  | a :: rest =>
    match decodeNum st.cfg a with
    | .error e => fail st e
    | .ok av =>
      match encodeNumChecked st.cfg (f av) with
      | .error e => fail st e
      | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }

/-- Helper for binary numeric op `[a, b]` (head = `b`, next = `a`). -/
def binaryNumOp (st : VmState) (f : Int → Int → Int) : VmState :=
  match st.stack with
  | b :: a :: rest =>
    match decodeNum st.cfg a, decodeNum st.cfg b with
    | .ok av, .ok bv =>
      match encodeNumChecked st.cfg (f av bv) with
      | .error e => fail st e
      | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }
    | .error e, _ => fail st e
    | _, .error e => fail st e
  | _ => fail st .stackUnderflow

/-- Helper for binary boolean comparison `[a, b]` (head = `b`, next = `a`). -/
def binaryCmpOp (st : VmState) (f : Int → Int → Bool) : VmState :=
  match st.stack with
  | b :: a :: rest =>
    match decodeNum st.cfg a, decodeNum st.cfg b with
    | .ok av, .ok bv =>
      { st with stack := encodeBool (f av bv) :: rest, ip := st.ip + 1 }
    | .error e, _ => fail st e
    | _, .error e => fail st e
  | _ => fail st .stackUnderflow

/-- Encode extended token category (reversed 32B category + optional capability byte). -/
def encodeTokenCategory (tok : Option TokenData) : ByteArray :=
  match tok with
  | none => ByteArray.empty
  | some t =>
    let revCat := reverseBytes t.category
    match t.nft with
    | none => revCat
    | some nft =>
      match nft.capability with
      | .none => revCat
      | .mutable => revCat.push 0x01
      | .minting => revCat.push 0x02

/-- Encode token commitment (empty if no NFT). -/
def encodeTokenCommitment (tok : Option TokenData) : ByteArray :=
  match tok with
  | none => ByteArray.empty
  | some t =>
    match t.nft with
    | none => ByteArray.empty
    | some nft => nft.commitment

/-- Encode token fungible amount (0 if no token). -/
def encodeTokenAmount (tok : Option TokenData) : ByteArray :=
  match tok with
  | none => ByteArray.empty
  | some t => encodeScriptNum t.amount

/-- Execute a non-control-flow instruction in an active branch.
    Separated from `stepOne` so Lean 4 synthesizes clean per-opcode equational theorems! -/
def stepActive (st : VmState) (op : Opcode) : VmState :=
  match op with
  -- Data pushes
  | .push kind data =>
    if st.cfg.requireMinimalEncoding && !isMinimalPush kind data then
      fail st .nonMinimalPush
    else
      pushChecked st data st.stack
  | .op1Negate =>
    { st with stack := ByteArray.mk #[0x81] :: st.stack, ip := st.ip + 1 }
  | .opSmallInt n =>
    { st with stack := encodeScriptNum (Int.ofNat n) :: st.stack, ip := st.ip + 1 }
  | .opNop =>
    { st with ip := st.ip + 1 }
  | .opVerify =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest =>
      if toBool top then { st with stack := rest, ip := st.ip + 1 }
      else fail st .failedVerify
  | .opReturn =>
    fail st .calledReturn
  -- Stack ops
  | .opToAltStack =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest => { st with stack := rest, altStack := top :: st.altStack, ip := st.ip + 1 }
  | .opFromAltStack =>
    match st.altStack with
    | [] => fail st .altStackUnderflow
    | top :: rest => { st with stack := top :: st.stack, altStack := rest, ip := st.ip + 1 }
  | .op2Drop =>
    match st.stack with
    | _ :: _ :: rest => { st with stack := rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .op2Dup =>
    match st.stack with
    | b :: a :: rest => { st with stack := b :: a :: b :: a :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .op3Dup =>
    match st.stack with
    | c :: b :: a :: rest => { st with stack := c :: b :: a :: c :: b :: a :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .op2Over =>
    match st.stack with
    | d :: c :: b :: a :: rest => { st with stack := b :: a :: d :: c :: b :: a :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .op2Rot =>
    match st.stack with
    | f :: e :: d :: c :: b :: a :: rest =>
      { st with stack := b :: a :: f :: e :: d :: c :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .op2Swap =>
    match st.stack with
    | d :: c :: b :: a :: rest => { st with stack := b :: a :: d :: c :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opIfDup =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest =>
      if toBool top then { st with stack := top :: top :: rest, ip := st.ip + 1 }
      else { st with ip := st.ip + 1 }
  | .opDepth =>
    { st with stack := encodeScriptNum (Int.ofNat st.stack.length) :: st.stack, ip := st.ip + 1 }
  | .opDrop =>
    match st.stack with
    | _ :: rest => { st with stack := rest, ip := st.ip + 1 }
    | [] => fail st .stackUnderflow
  | .opDup =>
    match st.stack with
    | top :: rest => { st with stack := top :: top :: rest, ip := st.ip + 1 }
    | [] => fail st .stackUnderflow
  | .opNip =>
    match st.stack with
    | b :: _ :: rest => { st with stack := b :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opOver =>
    match st.stack with
    | b :: a :: rest => { st with stack := a :: b :: a :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opPick =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidStackIndex
        else
          match rest[idx.toNat]? with
          | none => fail st .invalidStackIndex
          | some item => { st with stack := item :: rest, ip := st.ip + 1 }
  | .opRoll =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidStackIndex
        else
          match removeAt idx.toNat rest with
          | none => fail st .invalidStackIndex
          | some (item, rest') => { st with stack := item :: rest', ip := st.ip + 1 }
  | .opRot =>
    match st.stack with
    | c :: b :: a :: rest => { st with stack := a :: c :: b :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opSwap =>
    match st.stack with
    | b :: a :: rest => { st with stack := a :: b :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opTuck =>
    match st.stack with
    | b :: a :: rest => { st with stack := b :: a :: b :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  -- Byte / splice ops
  | .opCat =>
    match st.stack with
    | b :: a :: rest => pushChecked st (a ++ b) rest
    | _ => fail st .stackUnderflow
  | .opSplit =>
    match st.stack with
    | idxBytes :: item :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 || idx.toNat > item.size then fail st .invalidSplitIndex
        else
          let k := idx.toNat
          let left := item.extract 0 k
          let right := item.extract k item.size
          { st with stack := right :: left :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opNum2Bin =>
    match st.stack with
    | lenBytes :: targetBytes :: rest =>
      match decodeNum st.cfg lenBytes with
      | .error e => fail st e
      | .ok targetLen =>
        if targetLen < 0 then
          fail st .insufficientLength
        else if st.cfg.maxStackItemLength != 0 && targetLen.toNat > st.cfg.maxStackItemLength then
          fail st .exceededMaxStackItemLength
        else
          match decodeNum st.cfg targetBytes (requireMinimal := false) (maxLen := st.cfg.maxStackItemLength) with
          | .error e => fail st e
          | .ok z =>
            match padScriptNum (encodeScriptNum z) targetLen.toNat with
            | none => fail st .insufficientLength
            | some padded => { st with stack := padded :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opBin2Num =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | targetBytes :: rest =>
      match decodeNum st.cfg targetBytes (requireMinimal := false) (maxLen := st.cfg.maxStackItemLength) with
      | .error e => fail st e
      | .ok z =>
        match encodeNumChecked st.cfg z with
        | .error e => fail st e
        | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }
  | .opSize =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest =>
      { st with stack := encodeScriptNum (Int.ofNat top.size) :: top :: rest, ip := st.ip + 1 }
  | .opReverseBytes =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest => { st with stack := reverseBytes top :: rest, ip := st.ip + 1 }
  -- Bitwise & BCH 2026 shifts
  | .opInvert =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest => { st with stack := invertBytes top :: rest, ip := st.ip + 1 }
  | .opAnd =>
    match st.stack with
    | b :: a :: rest =>
      match zipBytes (· &&& ·) a b with
      | none => fail st .mismatchedBitwiseLength
      | some r => { st with stack := r :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opOr =>
    match st.stack with
    | b :: a :: rest =>
      match zipBytes (· ||| ·) a b with
      | none => fail st .mismatchedBitwiseLength
      | some r => { st with stack := r :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opXor =>
    match st.stack with
    | b :: a :: rest =>
      match zipBytes (· ^^^ ·) a b with
      | none => fail st .mismatchedBitwiseLength
      | some r => { st with stack := r :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opEqual =>
    match st.stack with
    | b :: a :: rest => { st with stack := encodeBool (a == b) :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opEqualVerify =>
    match st.stack with
    | b :: a :: rest =>
      if a == b then { st with stack := rest, ip := st.ip + 1 }
      else fail st .failedVerify
    | _ => fail st .stackUnderflow
  | .opLShiftNum =>
    match st.stack with
    | bitsBytes :: numBytes :: rest =>
      match decodeNum st.cfg bitsBytes with
      | .error e => fail st e
      | .ok bits =>
        if bits < 0 then fail st .invalidShiftBitCount
        else
          match decodeNum st.cfg numBytes with
          | .error e => fail st e
          | .ok num =>
            if num == 0 then
              { st with stack := ByteArray.empty :: rest, ip := st.ip + 1 }
            else if st.cfg.maxStackItemLength != 0 && bits.toNat > st.cfg.maxStackItemLength * 8 then
              fail st .invalidShiftBitCount
            else
              let res := num * (Int.ofNat (2 ^ bits.toNat))
              match encodeNumChecked st.cfg res (maxLen := st.cfg.maxStackItemLength) with
              | .error e => fail st e
              | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opRShiftNum =>
    match st.stack with
    | bitsBytes :: numBytes :: rest =>
      match decodeNum st.cfg bitsBytes with
      | .error e => fail st e
      | .ok bits =>
        if bits < 0 then fail st .invalidShiftBitCount
        else
          match decodeNum st.cfg numBytes with
          | .error e => fail st e
          | .ok num =>
            if num == 0 then
              { st with stack := ByteArray.empty :: rest, ip := st.ip + 1 }
            else if bits.toNat > numBytes.size * 8 then
              let res : Int := if num < 0 then -1 else 0
              { st with stack := encodeScriptNum res :: rest, ip := st.ip + 1 }
            else
              let res := Int.fdiv num (Int.ofNat (2 ^ bits.toNat))
              match encodeNumChecked st.cfg res (maxLen := st.cfg.maxStackItemLength) with
              | .error e => fail st e
              | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opLShiftBin =>
    match st.stack with
    | bitsBytes :: binBytes :: rest =>
      match decodeNum st.cfg bitsBytes with
      | .error e => fail st e
      | .ok bits =>
        if bits < 0 then fail st .invalidShiftBitCount
        else { st with stack := binaryShiftLeft binBytes bits.toNat :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opRShiftBin =>
    match st.stack with
    | bitsBytes :: binBytes :: rest =>
      match decodeNum st.cfg bitsBytes with
      | .error e => fail st e
      | .ok bits =>
        if bits < 0 then fail st .invalidShiftBitCount
        else { st with stack := binaryShiftRight binBytes bits.toNat :: rest, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  -- Functions (CHIP-2025-05)
  | .opDefine =>
    match st.stack with
    | fnId :: fnBody :: rest =>
      if fnId.size > st.cfg.maxFunctionIdLength then
        fail st .invalidFunctionIdLength
      else if (fnLookup st.fnTable fnId).isSome then
        fail st .functionAlreadyDefined
      else
        { st with stack := rest, fnTable := (fnId, fnBody) :: st.fnTable, ip := st.ip + 1 }
    | _ => fail st .stackUnderflow
  | .opInvoke =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | fnId :: rest =>
      match fnLookup st.fnTable fnId with
      | none => fail st .functionUndefined
      | some fnBody =>
        match decodeBytecode fnBody with
        | none => fail st .malformedFunction
        | some newOps =>
          { st with
            stack := rest
            controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack
            ops := newOps
            ip := 0 }
  -- Arithmetic
  | .op1Add => unaryNumOp st (· + 1)
  | .op1Sub => unaryNumOp st (· - 1)
  | .opNegate => unaryNumOp st (- ·)
  | .opAbs => unaryNumOp st (fun x => if x < 0 then -x else x)
  | .opNot => unaryNumOp st (fun x => if x == 0 then 1 else 0)
  | .op0NotEqual => unaryNumOp st (fun x => if x == 0 then 0 else 1)
  | .opAdd => binaryNumOp st (· + ·)
  | .opSub => binaryNumOp st (· - ·)
  | .opMul => binaryNumOp st (· * ·)
  | .opDiv =>
    match st.stack with
    | b :: a :: rest =>
      match decodeNum st.cfg a, decodeNum st.cfg b with
      | .ok av, .ok bv =>
        if bv == 0 then fail st .divisionByZero
        else
          match encodeNumChecked st.cfg (Int.tdiv av bv) with
          | .error e => fail st e
          | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }
      | .error e, _ => fail st e
      | _, .error e => fail st e
    | _ => fail st .stackUnderflow
  | .opMod =>
    match st.stack with
    | b :: a :: rest =>
      match decodeNum st.cfg a, decodeNum st.cfg b with
      | .ok av, .ok bv =>
        if bv == 0 then fail st .divisionByZero
        else
          match encodeNumChecked st.cfg (Int.tmod av bv) with
          | .error e => fail st e
          | .ok bs => { st with stack := bs :: rest, ip := st.ip + 1 }
      | .error e, _ => fail st e
      | _, .error e => fail st e
    | _ => fail st .stackUnderflow
  | .opBoolAnd => binaryCmpOp st (fun a b => a != 0 && b != 0)
  | .opBoolOr => binaryCmpOp st (fun a b => a != 0 || b != 0)
  | .opNumEqual => binaryCmpOp st (· == ·)
  | .opNumEqualVerify =>
    match st.stack with
    | b :: a :: rest =>
      match decodeNum st.cfg a, decodeNum st.cfg b with
      | .ok av, .ok bv =>
        if av == bv then { st with stack := rest, ip := st.ip + 1 }
        else fail st .failedVerify
      | .error e, _ => fail st e
      | _, .error e => fail st e
    | _ => fail st .stackUnderflow
  | .opNumNotEqual => binaryCmpOp st (· != ·)
  | .opLessThan => binaryCmpOp st (· < ·)
  | .opGreaterThan => binaryCmpOp st (· > ·)
  | .opLessThanOrEqual => binaryCmpOp st (· ≤ ·)
  | .opGreaterThanOrEqual => binaryCmpOp st (· ≥ ·)
  | .opMin => binaryNumOp st (fun a b => if a < b then a else b)
  | .opMax => binaryNumOp st (fun a b => if a > b then a else b)
  | .opWithin =>
    match st.stack with
    | c :: b :: a :: rest =>
      match decodeNum st.cfg a, decodeNum st.cfg b, decodeNum st.cfg c with
      | .ok av, .ok bv, .ok cv =>
        { st with stack := encodeBool (bv ≤ av && av < cv) :: rest, ip := st.ip + 1 }
      | .error e, _, _ => fail st e
      | _, .error e, _ => fail st e
      | _, _, .error e => fail st e
    | _ => fail st .stackUnderflow
  -- Crypto & code separator
  | .opSha256 =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest => { st with stack := Sha256.sha256 top :: rest, ip := st.ip + 1 }
  | .opHash256 =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | top :: rest => { st with stack := Sha256.hash256 top :: rest, ip := st.ip + 1 }
  | .opCodeSeparator =>
    { st with codeSep := st.ip + 1, ip := st.ip + 1 }
  -- Native introspection
  | .opInputIndex =>
    { st with stack := encodeScriptNum (Int.ofNat st.inputIndex) :: st.stack, ip := st.ip + 1 }
  | .opActiveBytecode =>
    let activeOps := st.ops.extract st.codeSep st.ops.size
    pushChecked st (encodeBytecode activeOps) st.stack
  | .opTxVersion =>
    { st with stack := encodeScriptNum st.tx.version :: st.stack, ip := st.ip + 1 }
  | .opTxInputCount =>
    { st with stack := encodeScriptNum (Int.ofNat st.tx.inputs.size) :: st.stack, ip := st.ip + 1 }
  | .opTxOutputCount =>
    { st with stack := encodeScriptNum (Int.ofNat st.tx.outputs.size) :: st.stack, ip := st.ip + 1 }
  | .opTxLocktime =>
    { st with stack := encodeScriptNum (Int.ofNat st.tx.locktime) :: st.stack, ip := st.ip + 1 }
  | .opUtxoValue =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidUtxoIndex
        else
          match st.tx.sourceOutputs[idx.toNat]? with
          | none => fail st .invalidUtxoIndex
          | some u => { st with stack := encodeScriptNum u.valueSatoshis :: rest, ip := st.ip + 1 }
  | .opUtxoBytecode =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidUtxoIndex
        else
          match st.tx.sourceOutputs[idx.toNat]? with
          | none => fail st .invalidUtxoIndex
          | some u => pushChecked st u.lockingBytecode rest
  | .opOutpointTxHash =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidInputIndex
        else
          match st.tx.inputs[idx.toNat]? with
          | none => fail st .invalidInputIndex
          | some inp => { st with stack := reverseBytes inp.outpointTxHash :: rest, ip := st.ip + 1 }
  | .opOutpointIndex =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidInputIndex
        else
          match st.tx.inputs[idx.toNat]? with
          | none => fail st .invalidInputIndex
          | some inp => { st with stack := encodeScriptNum (Int.ofNat inp.outpointIndex) :: rest, ip := st.ip + 1 }
  | .opInputBytecode =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidInputIndex
        else
          match st.tx.inputs[idx.toNat]? with
          | none => fail st .invalidInputIndex
          | some inp => pushChecked st inp.unlockingBytecode rest
  | .opInputSequenceNumber =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidInputIndex
        else
          match st.tx.inputs[idx.toNat]? with
          | none => fail st .invalidInputIndex
          | some inp => { st with stack := encodeScriptNum (Int.ofNat inp.sequenceNumber) :: rest, ip := st.ip + 1 }
  | .opOutputValue =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidOutputIndex
        else
          match st.tx.outputs[idx.toNat]? with
          | none => fail st .invalidOutputIndex
          | some out => { st with stack := encodeScriptNum out.valueSatoshis :: rest, ip := st.ip + 1 }
  | .opOutputBytecode =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidOutputIndex
        else
          match st.tx.outputs[idx.toNat]? with
          | none => fail st .invalidOutputIndex
          | some out => pushChecked st out.lockingBytecode rest
  | .opUtxoTokenCategory =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidUtxoIndex
        else
          match st.tx.sourceOutputs[idx.toNat]? with
          | none => fail st .invalidUtxoIndex
          | some u => { st with stack := encodeTokenCategory u.token :: rest, ip := st.ip + 1 }
  | .opUtxoTokenCommitment =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidUtxoIndex
        else
          match st.tx.sourceOutputs[idx.toNat]? with
          | none => fail st .invalidUtxoIndex
          | some u => pushChecked st (encodeTokenCommitment u.token) rest
  | .opUtxoTokenAmount =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidUtxoIndex
        else
          match st.tx.sourceOutputs[idx.toNat]? with
          | none => fail st .invalidUtxoIndex
          | some u => { st with stack := encodeTokenAmount u.token :: rest, ip := st.ip + 1 }
  | .opOutputTokenCategory =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidOutputIndex
        else
          match st.tx.outputs[idx.toNat]? with
          | none => fail st .invalidOutputIndex
          | some out => { st with stack := encodeTokenCategory out.token :: rest, ip := st.ip + 1 }
  | .opOutputTokenCommitment =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidOutputIndex
        else
          match st.tx.outputs[idx.toNat]? with
          | none => fail st .invalidOutputIndex
          | some out => pushChecked st (encodeTokenCommitment out.token) rest
  | .opOutputTokenAmount =>
    match st.stack with
    | [] => fail st .stackUnderflow
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 then fail st .invalidOutputIndex
        else
          match st.tx.outputs[idx.toNat]? with
          | none => fail st .invalidOutputIndex
          | some out => { st with stack := encodeTokenAmount out.token :: rest, ip := st.ip + 1 }
  | .opUnknown b => fail st (.unsupportedOpcode b)
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => st

/-- Execute a single instruction at `st.ip`. Control-flow ops always execute; others gate on `executionIsActive`. -/
def stepOne (st : VmState) (op : Opcode) : VmState :=
  let active := executionIsActive st.controlStack
  match op with
  | .opIf =>
    if active then
      match st.stack with
      | [] => fail st .stackUnderflow
      | top :: rest =>
        { st with stack := rest, controlStack := .cond (toBool top) :: st.controlStack, ip := st.ip + 1 }
    else
      { st with controlStack := .cond false :: st.controlStack, ip := st.ip + 1 }
  | .opNotIf =>
    if active then
      match st.stack with
      | [] => fail st .stackUnderflow
      | top :: rest =>
        { st with stack := rest, controlStack := .cond (!toBool top) :: st.controlStack, ip := st.ip + 1 }
    else
      { st with controlStack := .cond false :: st.controlStack, ip := st.ip + 1 }
  | .opElse =>
    match st.controlStack with
    | .cond b :: rest =>
      { st with controlStack := .cond (!b) :: rest, ip := st.ip + 1 }
    | _ => fail st .unexpectedElse
  | .opEndIf =>
    match st.controlStack with
    | .cond _ :: rest =>
      { st with controlStack := rest, ip := st.ip + 1 }
    | _ => fail st .unexpectedEndIf
  | .opBegin =>
    if active then
      { st with controlStack := .loop st.ip false :: st.controlStack, ip := st.ip + 1 }
    else
      { st with controlStack := .loop 0 true :: st.controlStack, ip := st.ip + 1 }
  | .opUntil =>
    match st.controlStack with
    | .loop startIp inactive :: rest =>
      if !active then
        if inactive then
          { st with controlStack := rest, ip := st.ip + 1 }
        else
          fail st .unexpectedUntilMissingEndIf
      else
        match st.stack with
        | [] => fail st .stackUnderflow
        | top :: srest =>
          if toBool top then
            { st with stack := srest, controlStack := rest, ip := st.ip + 1 }
          else
            { st with stack := srest, ip := startIp + 1 }
    | _ => fail st .unexpectedUntil
  | other =>
    if !active then { st with ip := st.ip + 1 }
    else stepActive st other

/-- Pop completed `OP_INVOKE` call frames when `st.ip ≥ st.ops.size`. -/
def unwindFrames (st : VmState) (limit : Nat) : VmState :=
  match limit with
  | 0 => st
  | n + 1 =>
    if st.ip ≥ st.ops.size then
      match st.controlStack with
      | .callFrame savedOps savedIp savedCodeSep :: rest =>
        unwindFrames { st with ops := savedOps, ip := savedIp, codeSep := savedCodeSep, controlStack := rest } n
      | _ => st
    else st

/-- Run a `VmState` for at most `fuel` steps. -/
def runLoop (fuel : Nat) (st : VmState) : VmState :=
  match st.error with
  | some _ => st
  | none =>
    let st' := unwindFrames st (st.controlStack.length + 1)
    if h : st'.ip < st'.ops.size then
      match fuel with
      | 0 => fail st' .outOfFuel
      | fuel' + 1 =>
        let op := st'.ops[st'.ip]'h
        runLoop fuel' (stepOne st' op)
    else
      if st'.controlStack.isEmpty then st'
      else fail st' .unclosedControlStack

/-- Execute a decoded opcode array on an initial stack, returning the final `VmState`. -/
def evalOps (ops : Array Opcode) (initStack : List ByteArray)
    (tx : Tx := {}) (inputIndex : Nat := 0) (cfg : VmConfig := VmConfig.bch2026)
    (fuel : Nat := 1000000) : VmState :=
  runLoop fuel {
    ops := ops
    ip := 0
    codeSep := 0
    stack := initStack
    altStack := []
    controlStack := []
    fnTable := []
    tx := tx
    inputIndex := inputIndex
    cfg := cfg
    error := none
  }

/-- Execute raw bytecode on an initial stack. -/
def evalScript (bytecode : ByteArray) (initStack : List ByteArray)
    (tx : Tx := {}) (inputIndex : Nat := 0) (cfg : VmConfig := VmConfig.bch2026)
    (fuel : Nat := 1000000) : VmState :=
  match decodeBytecode bytecode with
  | none => { tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .malformedBytecode }
  | some ops => evalOps ops initStack tx inputIndex cfg fuel

/-- Recognize P2SH32 locking bytecode: `OP_HASH256 (0xaa) OP_PUSHBYTES_32 (0x20) <32B hash> OP_EQUAL (0x87)`. -/
def isP2SH32 (locking : ByteArray) : Option ByteArray :=
  if locking.data.size == 35 && byteAt locking 0 == 0xaa && byteAt locking 1 == 0x20 && byteAt locking 34 == 0x87 then
    some (ByteArray.mk (locking.data.extract 2 34))
  else none

/-- Check that every instruction in an array is a push operation. -/
def allPushOnly (ops : Array Opcode) : Bool :=
  ops.all Opcode.isPush

/-- Final BCH 2026 clean-stack check: no error, empty control stack, single truthy stack item. -/
def isCleanAccept (st : VmState) : Bool :=
  match st.error, st.controlStack, st.stack with
  | none, [], [top] => toBool top
  | _, _, _ => false

/-- Evaluate a single transaction input (unlocking + locking, supporting P2S and P2SH32). -/
def evalInput (tx : Tx) (inputIndex : Nat) (cfg : VmConfig := VmConfig.bch2026) (fuel : Nat := 1000000) : VmState :=
  match tx.inputs[inputIndex]?, tx.sourceOutputs[inputIndex]? with
  | some inp, some utxo =>
    match decodeBytecode inp.unlockingBytecode with
    | none => { tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .malformedBytecode }
    | some unlockOps =>
      if cfg.requirePushOnlyUnlocking && !allPushOnly unlockOps then
        { tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .nonPushOnlyUnlocking }
      else
        let stUnlock := evalOps unlockOps [] tx inputIndex cfg fuel
        match stUnlock.error with
        | some _ => stUnlock
        | none =>
          match isP2SH32 utxo.lockingBytecode with
          | some expectedHash =>
            -- P2SH32: pop redeem script from unlocking stack, verify HASH256, run redeem script
            match stUnlock.stack with
            | [] => { stUnlock with error := some .stackUnderflow }
            | redeemScript :: restStack =>
              if Sha256.hash256 redeemScript != expectedHash then
                { stUnlock with error := some .p2shHashMismatch }
              else
                let stRedeem := evalScript redeemScript restStack tx inputIndex cfg fuel
                if stRedeem.error.isSome then stRedeem
                else if isCleanAccept stRedeem then stRedeem
                else { stRedeem with error := some .cleanStackFailed }
          | none =>
            -- P2S (direct locking bytecode execution)
            let stLock := evalScript utxo.lockingBytecode stUnlock.stack tx inputIndex cfg fuel
            if stLock.error.isSome then stLock
            else if isCleanAccept stLock then stLock
            else { stLock with error := some .cleanStackFailed }
  | _, _ => { tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .invalidInputIndex }

/-- Predicate: input `i` of transaction `tx` evaluates cleanly to a single truthy stack item under `fuel`. -/
def InputAccepts (tx : Tx) (i : Nat) (cfg : VmConfig := VmConfig.bch2026) (fuel : Nat := 1000000) : Prop :=
  (evalInput tx i cfg fuel).error = none ∧ isCleanAccept (evalInput tx i cfg fuel) = true

/-- Predicate: `tx` is well-formed (`inputs.size == sourceOutputs.size`) and every input accepts. -/
def AcceptsTx (tx : Tx) (cfg : VmConfig := VmConfig.bch2026) (fuel : Nat := 1000000) : Prop :=
  tx.inputs.size = tx.sourceOutputs.size ∧
  ∀ i : Nat, i < tx.inputs.size → InputAccepts tx i cfg fuel

/-- Executable boolean transaction validator corresponding to `AcceptsTx`. -/
def checkTx (tx : Tx) (cfg : VmConfig := VmConfig.bch2026) (fuel : Nat := 1000000) : Bool :=
  tx.inputs.size == tx.sourceOutputs.size &&
  (List.range tx.inputs.size).all fun i =>
    let st := evalInput tx i cfg fuel
    st.error.isNone && isCleanAccept st

end CashVM
