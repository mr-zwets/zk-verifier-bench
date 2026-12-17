import CashVM.Hoare
import CashVM.WhirD13CertArith

/-!
# CashVM.HoareStep

Continuation-passing `RunsTo` combinators (`rt_*`), missing single-step lemmas
(`step1_div`, `step1_gt`, `step1_le`, `step1_or`, `step1_xor`), chunked pure-kernel
bytecode decoding (`decode_of_chunks_eq`), and O(1)-depth chunk lookup helpers for
compositional certification of large orchestrator bodies without kernel timeouts.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.HoareStep

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Cert

/-! ## Section 1: Additional Single-Step Lemmas (`DIV`, `GT`, `LE`, `OR`, `XOR`) -/

theorem step1_div (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opDiv)
    (ha : FitsNum a) (hb : FitsNum b) (hb0 : b ≠ 0) (hr : FitsNum (Int.tdiv a b))
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.tdiv a b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opDiv he hip hop
  unfold stepOne stepActive
  have hbeq : (b == 0) = false := beq_false_of_ne hb0
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb,
        hbeq, encodeNumChecked_okCfg hcfg hr]

theorem step1_gt (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opGreaterThan)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeBool (decide (a > b)) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opGreaterThan he hip hop
  unfold stepOne stepActive binaryCmpOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]

theorem step1_le (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opLessThanOrEqual)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeBool (decide (a ≤ b)) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opLessThanOrEqual he hip hop
  unfold stepOne stepActive binaryCmpOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]

theorem step1_or (st : VmState) (a b out : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOr)
    (hs : st.stack = b :: a :: r) (hzip : zipBytes (· ||| ·) a b = some out) :
    RunsTo 1 st { st with stack := out :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOr he hip hop
  unfold stepOne stepActive
  simp [hact, hs, hzip]

theorem step1_xor (st : VmState) (a b out : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opXor)
    (hs : st.stack = b :: a :: r) (hzip : zipBytes (· ^^^ ·) a b = some out) :
    RunsTo 1 st { st with stack := out :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opXor he hip hop
  unfold stepOne stepActive
  simp [hact, hs, hzip]

/-! ## Section 2: Cost Casting & Chunked Bytecode Decoding -/

theorem rt_cast_cost {c1 c2 : Nat} {st1 st2 : VmState} (heq : c1 = c2) (h : RunsTo c1 st1 st2) :
    RunsTo c2 st1 st2 :=
  heq ▸ h

/-- Pure-kernel chunked bytecode decoding: split a large body into byte chunks `bChunks`
    and opcode chunks `oChunks` so each chunk checks in milliseconds with ZERO `native_decide`. -/
theorem decode_of_chunks_eq (body : ByteArray) (ops : Array Opcode)
    (bChunks : List (List UInt8)) (oChunks : List (Array Opcode))
    (hb : body.data.toList = bChunks.flatten)
    (ho : ops.toList = (oChunks.map Array.toList).flatten)
    (hmatch : bChunks.length = oChunks.length ∧
      ∀ (i : Nat) (h1 : i < bChunks.length) (h2 : i < oChunks.length),
        bChunks[i]'h1 = ((oChunks[i]'h2).toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (hcan : ∀ o ∈ oChunks, o.all WhirD13Bytes.validOpEncoding = true) :
    decodeBytecode body = some ops := by
  apply decode_of_list_eq body ops
  · rw [hb, ho]
    have hflat : ∀ (l : List (Array Opcode)),
        ((l.map Array.toList).flatten.map (fun o => (encodeOpcode o).data.toList)).flatten =
        (l.map (fun arr => (arr.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)).flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih]
    rw [hflat]
    congr 1
    apply List.ext_getElem
    · rw [List.length_map]; exact hmatch.1
    · intro i h1 h2
      have h2' : i < oChunks.length := by simpa [List.length_map] using h2
      simp only [List.getElem_map]
      exact hmatch.2 i h1 h2'
  · rw [Array.all_eq_true]
    intro i hi
    have hmem : ops[i]'hi ∈ ops.toList := by simp
    rw [ho, List.mem_flatten] at hmem
    rcases hmem with ⟨l, hl, hxl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨arr, harr, rfl⟩
    have ha := hcan arr harr
    rw [Array.all_eq_true] at ha
    rcases List.getElem_of_mem hxl with ⟨j, hj, hxj⟩
    have hget : arr.toList[j]'hj = arr[j]'(by simpa using hj) := rfl
    rw [← hxj, hget]
    exact ha j (by simpa using hj)

/-! ## Section 3: Continuation-Passing `rt_*` Step Combinators -/

theorem rt_push {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (kind : PushKind) (data : ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .push kind data)
    (hmin : isMinimalPush kind data = true) (hsz : data.data.size ≤ 10000)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := data :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_push _ kind data rfl hcfg hact hip hop hmin hsz) hnext

theorem rt_smallInt {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (n : Nat) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opSmallInt n)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_smallInt _ n rfl hact hip hop) hnext

theorem rt_op1Negate {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .op1Negate)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := ByteArray.mk #[0x81] :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_op1Negate _ rfl hact hip hop) hnext

theorem rt_dup {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDup)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := a :: a :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_dup _ a r rfl hact hip hop rfl) hnext

theorem rt_drop {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDrop)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_drop _ a r rfl hact hip hop rfl) hnext

theorem rt_2drop {ops ip cs b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .op2Drop)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_2drop _ b a r rfl hact hip hop rfl) hnext

theorem rt_2dup {ops ip cs b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .op2Dup)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := b :: a :: b :: a :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_2dup _ b a r rfl hact hip hop rfl) hnext

theorem rt_swap {ops ip cs b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opSwap)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := a :: b :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_swap _ b a r rfl hact hip hop rfl) hnext

theorem rt_over {ops ip cs b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOver)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := a :: b :: a :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_over _ b a r rfl hact hip hop rfl) hnext

theorem rt_nip {ops ip cs b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opNip)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := b :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_nip _ b a r rfl hact hip hop rfl) hnext

theorem rt_rot {ops ip cs c_ b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opRot)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := a :: c_ :: b :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := c_ :: b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_rot _ c_ b a r rfl hact hip hop rfl) hnext

theorem rt_toAlt {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opToAltStack)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r,
                        altStack := a :: alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_toAltStack _ a r rfl hact hip hop rfl) hnext

theorem rt_fromAlt {ops ip cs r a ar ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opFromAltStack)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := a :: r,
                        altStack := ar, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := r, altStack := a :: ar,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_fromAltStack _ a ar rfl hact hip hop rfl) hnext

theorem rt_pick {ops ip cs n item r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opPick)
    (hn : FitsNum (Int.ofNat n)) (hget : r[n]? = some item)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := item :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_pick _ n item r rfl hcfg hact hip hop hn rfl hget) hnext

theorem rt_roll {ops ip cs n item r r' alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opRoll)
    (hn : FitsNum (Int.ofNat n)) (hrm : removeAt n r = some (item, r'))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := item :: r',
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_roll _ n item r r' rfl hcfg hact hip hop hn rfl hrm) hnext

theorem rt_size {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opSize)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.ofNat a.data.size) :: a :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_size _ a r rfl hact hip hop rfl) hnext

theorem rt_depth {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDepth)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.ofNat sk.length) :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_depth _ rfl hact hip hop) hnext

theorem rt_cat {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opCat)
    (hsz : (a ++ b).data.size ≤ 10000)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := (a ++ b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_cat _ a b r rfl hcfg hact hip hop rfl hsz) hnext

theorem rt_split {ops ip cs k item r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opSplit)
    (hk : FitsNum (Int.ofNat k)) (hle : k ≤ item.size)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := item.extract k item.size :: item.extract 0 k :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: item :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_split _ k item r rfl hcfg hact hip hop hk rfl hle) hnext

theorem rt_bin2num {ops ip cs bs r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opBin2Num)
    (hsz : bs.data.size ≤ 10000) (hr : FitsNum (decodeScriptNum bs))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (decodeScriptNum bs) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := bs :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_bin2num _ bs r rfl hcfg hact hip hop rfl hsz hr) hnext

theorem rt_num2bin {ops ip cs len z out r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opNum2Bin)
    (hlen : FitsNum (Int.ofNat len)) (hlenMax : len ≤ 10000) (hz : FitsNum z)
    (hpad : padScriptNum (encodeScriptNum z) len = some out)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := out :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs,
                     stack := encodeScriptNum (Int.ofNat len) :: encodeScriptNum z :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_num2bin _ len z out r rfl hcfg hact hip hop hlen hlenMax hz rfl hpad) hnext

theorem rt_add {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opAdd)
    (ha : FitsNum a) (hb : FitsNum b) (hab : FitsNum (a + b))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (a + b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_add _ a b r rfl hcfg hact hip hop ha hb hab rfl) hnext

theorem rt_sub {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opSub)
    (ha : FitsNum a) (hb : FitsNum b) (hab : FitsNum (a - b))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (a - b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_sub _ a b r rfl hcfg hact hip hop ha hb hab rfl) hnext

theorem rt_mul {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opMul)
    (ha : FitsNum a) (hb : FitsNum b) (hab : FitsNum (a * b))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (a * b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_mul _ a b r rfl hcfg hact hip hop ha hb hab rfl) hnext

theorem rt_div {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDiv)
    (ha : FitsNum a) (hb : FitsNum b) (hb0 : b ≠ 0) (hab : FitsNum (Int.tdiv a b))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.tdiv a b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_div _ a b r rfl hcfg hact hip hop ha hb hb0 hab rfl) hnext

theorem rt_mod {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opMod)
    (ha : FitsNum a) (hb : FitsNum b) (hb0 : b ≠ 0) (hab : FitsNum (Int.tmod a b))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.tmod a b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_mod _ a b r rfl hcfg hact hip hop ha hb hb0 hab rfl) hnext

theorem rt_1add {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .op1Add)
    (ha : FitsNum a) (ha1 : FitsNum (a + 1))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (a + 1) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_1add _ a r rfl hcfg hact hip hop ha ha1 rfl) hnext

theorem rt_1sub {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .op1Sub)
    (ha : FitsNum a) (ha1 : FitsNum (a - 1))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (a - 1) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_1sub _ a r rfl hcfg hact hip hop ha ha1 rfl) hnext

theorem rt_not {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opNot)
    (ha : FitsNum a)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (if a == 0 then 1 else 0) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_not _ a r rfl hcfg hact hip hop ha rfl) hnext

theorem rt_lshift {ops ip cs x s r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opLShiftNum)
    (hx : FitsNum x) (hs : FitsNum (Int.ofNat s)) (hsMax : s ≤ 80000)
    (hres : FitsNum (x * Int.ofNat (2 ^ s)))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (x * Int.ofNat (2 ^ s)) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs,
                     stack := encodeScriptNum (Int.ofNat s) :: encodeScriptNum x :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_lshiftnum _ x s r rfl hcfg hact hip hop hx hs hsMax hres rfl) hnext

theorem rt_rshift {ops ip cs x s r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opRShiftNum)
    (hx : FitsNum x) (hs : FitsNum (Int.ofNat s)) (hx0 : 0 ≤ x)
    (hres : FitsNum (Int.fdiv x (Int.ofNat (2 ^ s))))
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.fdiv x (Int.ofNat (2 ^ s))) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs,
                     stack := encodeScriptNum (Int.ofNat s) :: encodeScriptNum x :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_rshiftnum _ x s r rfl hcfg hact hip hop hx hs hx0 hres rfl) hnext

theorem rt_lt {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opLessThan)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeBool (decide (a < b)) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_lt _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_gt {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opGreaterThan)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeBool (decide (a > b)) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_gt _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_le {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opLessThanOrEqual)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeBool (decide (a ≤ b)) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_le _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_min {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opMin)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (if a < b then a else b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_min _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_max {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opMax)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (if a > b then a else b) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_max _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_numEq {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opNumEqual)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeBool (decide (a = b)) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_numEqual _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_numEqVerify {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opNumEqualVerify)
    (ha : FitsNum a) (hb : FitsNum b) (hab : a = b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_numEqualVerify _ a b r rfl hcfg hact hip hop ha hb hab rfl) hnext

theorem rt_eqVerify {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opEqualVerify)
    (hab : a = b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_equalVerify _ a b r rfl hact hip hop rfl hab) hnext

theorem rt_verify {ops ip cs top r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opVerify)
    (ht : toBool top = true)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := top :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_verify _ top r rfl hact hip hop rfl ht) hnext

theorem rt_sha256 {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opSha256)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := Sha256.sha256 a :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_sha256 _ a r rfl hact hip hop rfl) hnext

theorem rt_or {ops ip cs a b out r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opOr)
    (hzip : zipBytes (· ||| ·) a b = some out)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := out :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_or _ a b out r rfl hact hip hop rfl hzip) hnext

theorem rt_xor {ops ip cs a b out r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opXor)
    (hzip : zipBytes (· ^^^ ·) a b = some out)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := out :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_xor _ a b out r rfl hact hip hop rfl hzip) hnext

theorem rt_inputIndex {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInputIndex)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.ofNat idx) :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_inputIndex _ rfl hact hip hop) hnext

theorem rt_inputBytecode {ops ip cs k inp r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInputBytecode)
    (hk : FitsNum (Int.ofNat k)) (hget : tx.inputs[k]? = some inp)
    (hsz : inp.unlockingBytecode.data.size ≤ 10000)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := inp.unlockingBytecode :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_inputBytecode _ k inp r rfl hcfg hact hip hop hk rfl hget hsz) hnext

theorem rt_invoke {ops ip cs fnId bodyBytes bodyOps spec rest sout alt altOut fn fnOut cost c stEnd tx idx cfg ctrl}
    (hfnSpec : FnSpec bodyOps spec)
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hlook : fnLookup fn fnId = some bodyBytes)
    (hdec : decodeBytecode bodyBytes = some bodyOps)
    (hspec : spec tx idx cfg fn rest alt cost sout altOut fnOut)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := sout,
                        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + cost + c) { ops, ip, codeSep := cs, stack := fnId :: rest,
                            altStack := alt, controlStack := ctrl, fnTable := fn,
                            tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (invoke_spec_fn hfnSpec _ fnId bodyBytes rest sout altOut fnOut cost rfl hact hip hop rfl hlook hdec hspec) hnext

/-! ## Section 4: Chunked Array Indexing Helpers -/

theorem getElem_append_chunk {pre mid post : Array Opcode} {i : Nat}
    (hi : i < mid.size) :
    ((pre ++ mid) ++ post)[pre.size + i]'(by simp [Array.size_append]; omega) = mid[i]'hi := by
  rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
  rw [Array.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

end CashVM.HoareStep
