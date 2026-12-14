/-!
# CashVM.Types

Transaction model, CashTokens data, VM configuration, control stack, and VM
state for BCH 2026 (`BCH_2026_05`) consensus semantics.
-/

namespace CashVM

instance : Repr ByteArray where
  reprPrec bs p := reprPrec bs.data p

instance : BEq ByteArray where
  beq a b := a.data == b.data

instance : DecidableEq ByteArray := fun a b =>
  match decEq a.data b.data with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg ByteArray.data heq))

instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := by
    have hd : a.data = b.data := eq_of_beq h
    cases a; cases b; cases hd; rfl
  rfl {a} := beq_self_eq_true a.data

/-- CashTokens NFT capability (CHIP-2022-02). -/
inductive NftCapability where
  | none
  | mutable
  | minting
  deriving DecidableEq, Repr

/-- CashTokens NFT data attached to an output/UTXO. -/
structure NftData where
  capability : NftCapability := .none
  commitment : ByteArray := ByteArray.empty
  deriving Repr

/-- CashTokens data attached to an output/UTXO. -/
structure TokenData where
  /-- 32-byte token category in wire/txid order (reversed by `OP_*TOKENCATEGORY`). -/
  category : ByteArray := ByteArray.empty
  amount : Int := 0
  nft : Option NftData := none
  deriving Repr

/-- A BCH transaction output (or spent UTXO source output). -/
structure TxOutput where
  valueSatoshis : Int := 0
  lockingBytecode : ByteArray := ByteArray.empty
  token : Option TokenData := none
  deriving Repr

/-- A BCH transaction input. -/
structure TxInput where
  outpointTxHash : ByteArray := ByteArray.empty
  outpointIndex : Nat := 0
  unlockingBytecode : ByteArray := ByteArray.empty
  sequenceNumber : Nat := 0xffffffff
  deriving Repr

/-- A complete BCH transaction together with its resolved source outputs (UTXOs). -/
structure Tx where
  version : Int := 2
  inputs : Array TxInput := #[]
  outputs : Array TxOutput := #[]
  sourceOutputs : Array TxOutput := #[]
  locktime : Nat := 0
  deriving Repr

/-- VM execution errors matching BCH 2026 / `@bitauth/libauth`. -/
inductive VmError where
  | malformedBytecode
  | nonPushOnlyUnlocking
  | nonMinimalPush
  | nonMinimalNumber
  | numberOutOfRange
  | stackUnderflow
  | altStackUnderflow
  | invalidStackIndex
  | invalidSplitIndex
  | insufficientLength
  | exceededMaxStackItemLength
  | divisionByZero
  | invalidShiftBitCount
  | mismatchedBitwiseLength
  | failedVerify
  | calledReturn
  | unexpectedElse
  | unexpectedEndIf
  | unexpectedUntil
  | unexpectedUntilMissingEndIf
  | unclosedControlStack
  | invalidFunctionIdLength
  | functionAlreadyDefined
  | functionUndefined
  | malformedFunction
  | invalidUtxoIndex
  | invalidInputIndex
  | invalidOutputIndex
  | unsupportedOpcode (op : UInt8)
  | cleanStackFailed
  | p2shHashMismatch
  | outOfFuel
  deriving DecidableEq, Repr

/-- BCH 2026 VM limits / configuration (loosened defaults matching consensus-mode bench or strict 2026). -/
structure VmConfig where
  maxStackItemLength : Nat := 10000
  maxVmNumberLength : Nat := 10000
  maxFunctionIdLength : Nat := 7
  requireMinimalEncoding : Bool := true
  requirePushOnlyUnlocking : Bool := true
  deriving Repr

/-- Standard BCH 2026 consensus configuration. -/
def VmConfig.bch2026 : VmConfig := {}

/-- Loosened configuration (no stack-item / VM-number byte cap) matching `zk-verifier-bench` consensus tests. -/
def VmConfig.unbounded : VmConfig := {
  maxStackItemLength := 0
  maxVmNumberLength := 0
  maxFunctionIdLength := 7
  requireMinimalEncoding := true
  requirePushOnlyUnlocking := true
}

end CashVM
