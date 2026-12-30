import CashVM.Eval
import CashVM.Cost

/-!
# cashvm-eval CLI

Line-oriented evaluator for differential testing `CashVM.lean` against `@bitauth/libauth`.

Input (stdin): tab-separated commands, one per line:
- `SCRIPT\t<lockingHex>\t<unlockingHex>\t<mode>` (where mode = `bch2026` | `unbounded`)
- `TX\t<inputIndex>\t<version>\t<locktime>\t<mode>\t<inputsSpec>\t<sourceOutputsSpec>\t<outputsSpec>`
  where:
  - `inputsSpec`: `;`-separated `<outpointTxHashHex>,<outpointIndex>,<unlockingHex>,<seq>`
  - `sourceOutputsSpec` / `outputsSpec`: `;`-separated `<valueSats>,<lockingHex>,<tokCatHex>,<tokCap>,<tokCommitHex>,<tokAmt>`
  - `tokCap`: `none` | `immutable` | `mutable` | `minting` (`none` means no token)

Output (stdout): one line per request:
- `OK\t<stackItemHex0,stackItemHex1,...>` (bottom-to-top, matching libauth's `state.stack`)
- `ERR\t<errorName>`
-/

open CashVM

def hexVal (c : Char) : Option UInt8 :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (UInt8.ofNat (n - 48))
  else if 97 ≤ n && n ≤ 102 then some (UInt8.ofNat (n - 87))
  else if 65 ≤ n && n ≤ 70 then some (UInt8.ofNat (n - 55))
  else none

def fromHex (s : String) : ByteArray := Id.run do
  let cs := s.trimAscii.toString.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  let mut i := 0
  while i + 1 < cs.size do
    let hi := (hexVal cs[i]!).getD 0
    let lo := (hexVal cs[i + 1]!).getD 0
    out := out.push ((hi <<< 4) ||| lo)
    i := i + 2
  return out

def parseInt (s : String) : Int :=
  match s.trimAscii.toString.toInt? with
  | some z => z
  | none => 0

def parseNat (s : String) : Nat :=
  match s.trimAscii.toString.toNat? with
  | some n => n
  | none => 0

def parseConfig (mode : String) : VmConfig :=
  if mode.trimAscii.toString == "unbounded" then VmConfig.unbounded else VmConfig.bch2026

def splitCharNonEmpty (s : String) (sep : Char) : List String :=
  if s.trimAscii.toString.isEmpty then [] else s.splitOn sep.toString

def parseInputs (spec : String) : Array TxInput :=
  (splitCharNonEmpty spec ';').foldl (fun acc item =>
    let parts := item.splitOn ","
    let txHash := fromHex (parts.getD 0 "")
    let outIdx := parseNat (parts.getD 1 "0")
    let unlock := fromHex (parts.getD 2 "")
    let seq := parseNat (parts.getD 3 "4294967295")
    acc.push { outpointTxHash := txHash, outpointIndex := outIdx, unlockingBytecode := unlock, sequenceNumber := seq }
  ) #[]

def parseOutputs (spec : String) : Array TxOutput :=
  (splitCharNonEmpty spec ';').foldl (fun acc item =>
    let parts := item.splitOn ","
    let val := parseInt (parts.getD 0 "0")
    let lock := fromHex (parts.getD 1 "")
    let tokCat := parts.getD 2 ""
    let tokCap := parts.getD 3 "none"
    let tokCommit := parts.getD 4 ""
    let tokAmt := parseInt (parts.getD 5 "0")
    let tok : Option TokenData :=
      if tokCat.trimAscii.toString.isEmpty then none
      else
        let nft : Option NftData :=
          match tokCap.trimAscii.toString with
          | "immutable" => some { capability := .none, commitment := fromHex tokCommit }
          | "mutable" => some { capability := .mutable, commitment := fromHex tokCommit }
          | "minting" => some { capability := .minting, commitment := fromHex tokCommit }
          | _ => none
        some { category := fromHex tokCat, amount := tokAmt, nft := nft }
    acc.push { valueSatoshis := val, lockingBytecode := lock, token := tok }
  ) #[]

def formatStack (st : List ByteArray) : String :=
  String.intercalate "," (st.reverse.map Sha256.toHex)

def formatMetrics (m : VmMetrics) : String :=
  s!"{m.evalOps},{m.pushBytes},{m.arithCost},{m.hashIters},{opCostStd m},{opCostCons m}"

def formatStateCost (res : VmState × VmMetrics) : String :=
  let (st, m) := res
  match st.error with
  | some err => s!"ERR\t{reprStr err}"
  | none => s!"OK\t{st.stack.length}\t{formatStack st.stack}\t{formatMetrics m}"

def handleLine (line : String) : String :=
  let fields := line.splitOn "\t"
  match fields.getD 0 "" with
  | "RAW" =>
    -- Execute raw locking bytecode directly on raw unlocking stack (without clean-stack requirement),
    -- returning the full resulting stack (bottom-to-top) and exact BCH-2026 metrics!
    let locking := fromHex (fields.getD 1 "")
    let unlocking := fromHex (fields.getD 2 "")
    let cfg := parseConfig (fields.getD 3 "bch2026")
    let fuel := parseNat (fields.getD 4 "2000000")
    let tx : Tx := {
      version := 2
      inputs := #[{ unlockingBytecode := unlocking }]
      outputs := #[{ valueSatoshis := 0, lockingBytecode := ByteArray.empty }]
      sourceOutputs := #[{ valueSatoshis := 1000, lockingBytecode := locking }]
      locktime := 0
    }
    match decodeBytecode unlocking with
    | none => "ERR\tmalformedBytecode"
    | some uOps =>
      if cfg.requirePushOnlyUnlocking && !allPushOnly uOps then "ERR\tnonPushOnlyUnlocking"
      else
        let (stU, mU) := evalOpsCost uOps [] tx 0 cfg fuel 0
        if stU.error.isSome then formatStateCost (stU, mU)
        else
          formatStateCost (evalScriptCost locking stU.stack tx 0 cfg fuel mU)
  | "SCRIPT" =>
    let locking := fromHex (fields.getD 1 "")
    let unlocking := fromHex (fields.getD 2 "")
    let cfg := parseConfig (fields.getD 3 "bch2026")
    let fuel := parseNat (fields.getD 4 "2000000")
    let tx : Tx := {
      version := 2
      inputs := #[{ unlockingBytecode := unlocking }]
      outputs := #[{ valueSatoshis := 0, lockingBytecode := ByteArray.empty }]
      sourceOutputs := #[{ valueSatoshis := 1000, lockingBytecode := locking }]
      locktime := 0
    }
    formatStateCost (evalInputCost tx 0 cfg fuel)
  | "TX" =>
    let idx := parseNat (fields.getD 1 "0")
    let ver := parseInt (fields.getD 2 "2")
    let locktime := parseNat (fields.getD 3 "0")
    let cfg := parseConfig (fields.getD 4 "bch2026")
    let inputs := parseInputs (fields.getD 5 "")
    let sourceOutputs := parseOutputs (fields.getD 6 "")
    let outputs := parseOutputs (fields.getD 7 "")
    let fuel := parseNat (fields.getD 8 "2000000")
    let tx : Tx := {
      version := ver
      inputs := inputs
      outputs := outputs
      sourceOutputs := sourceOutputs
      locktime := locktime
    }
    formatStateCost (evalInputCost tx idx cfg fuel)
  | "TXRAW" =>
    let idx := parseNat (fields.getD 1 "0")
    let ver := parseInt (fields.getD 2 "2")
    let locktime := parseNat (fields.getD 3 "0")
    let cfg := parseConfig (fields.getD 4 "bch2026")
    let inputs := parseInputs (fields.getD 5 "")
    let sourceOutputs := parseOutputs (fields.getD 6 "")
    let outputs := parseOutputs (fields.getD 7 "")
    let fuel := parseNat (fields.getD 8 "2000000")
    let tx : Tx := {
      version := ver
      inputs := inputs
      outputs := outputs
      sourceOutputs := sourceOutputs
      locktime := locktime
    }
    match tx.inputs[idx]?, tx.sourceOutputs[idx]? with
    | some inp, some utxo =>
      match decodeBytecode inp.unlockingBytecode with
      | none => "ERR\tmalformedBytecode"
      | some uOps =>
        if cfg.requirePushOnlyUnlocking && !allPushOnly uOps then "ERR\tnonPushOnlyUnlocking"
        else
          let (stU, mU) := evalOpsCost uOps [] tx idx cfg fuel 0
          if stU.error.isSome then formatStateCost (stU, mU)
          else
            formatStateCost (evalScriptCost utxo.lockingBytecode stU.stack tx idx cfg fuel mU)
    | _, _ => "ERR\tinvalidInputIndex"
  | _ => "ERR\tunknownCommand"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAsciiEnd.toString
    if !trimmed.isEmpty then
      IO.println (handleLine trimmed)
