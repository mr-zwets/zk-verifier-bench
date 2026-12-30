import CashVM.WhirM2Blake3V2CertW0Part2

/-!
# CashVM.WhirM2Blake3V2CertW0Part3

Part 3 of the 100% separate-specification Lean 4 CashVM bytecode certification of
shipped **`m2v2FnBody_88`** (`id = 0x21`, `EVAL_W0_MASK`, 668 ops):

- `m2v2W0LayerShiftSpec` & `m2v2W0QuadTermSpec`: clean pure mathematical combinators
  capturing each GKR4 layer's shift-loop contribution and quad-masked-child term.
- `fn88_phase3_L0` (`ip = 363..444`): GKR4 layer 0 (`nVars = 2`, `off = 0`).
- `fn88_phase3_L123` (generic 30-op lemma) applied to GKR4 layers 1, 2, 3 (`ip = 444..538`).
- `fn88_phase3_L4` (`ip = 538..577`): GKR4 layer 4 (`nVars = 10`, `off = 0`, starts `blk2`).
- `fn88_phase3_L5` (`ip = 577..628`): GKR4 layer 5 (`nVars = 12`, `off = 55`, `eta · betaLu`).
- `fn88_phase4` (`ip = 628..668`, exact cost `152`): combines `blk0..blk3` with `eqHi`,
  multiplies by `pref`, packs to `24 B` via `PACK_EF_PK17`, and cleans stack.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: Pure Layer Shift & Quad Combinators + Small Constant Encodings -/

theorem m2v2_w0_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem w0p3_lk_n {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn)
    (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) (body : ByteArray)
    (hlk : fnLookup whirM2V2_fnTable (ByteArray.mk #[UInt8.ofNat n]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [m2v2_enc_small n h1 h16]; exact m2v2FnLookup_of_hasTable htbl hlk

/-- Pure mathematical specification of one GKR4 layer's shift-loop Libra mask contribution. -/
def m2v2W0LayerShift (eH eV : EF3) (sShift : Nat) (r0 : EF3) (rRest : List EF3) (ws : List Int) : EF3 :=
  let c0 := ws.getD 0 0
  let shA := m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)
  let shB := m2v2ShiftLoopSpec 5 rRest (ws.drop 10) shA.1 shA.2
  EF3.add (EF3.mul (unpack17 shB.2) (EF3.scale eH (Int.ofNat (2 ^ sShift))))
          (EF3.mul (unpack17 shB.1) eV)

/-- Pure mathematical specification of one GKR4 layer's quad-masked-child term (`blk3` step). -/
def m2v2W0QuadTerm (r0 mult mu t0 t1 : EF3) (ws8 : List Int) : EF3 :=
  let wBase := EF3.sub EF3.zero (EF3.mul (EF3.mul r0 (EF3.oneMinus r0)) mult)
  let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
  let w1 := EF3.mul t0 (EF3.oneMinus t1)
  let w2 := EF3.mul (EF3.oneMinus t0) t1
  let w3 := EF3.mul t0 t1
  let cs := fun i => unpack17 (ws8.getD i 0)
  let dotA := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 0) w0))
              (EF3.mul (cs 1) w1)) (EF3.mul (cs 2) w2)) (EF3.mul (cs 3) w3)
  let dotB := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 4) w0))
              (EF3.mul (cs 5) w1)) (EF3.mul (cs 6) w2)) (EF3.mul (cs 7) w3)
  EF3.add (EF3.mul dotA wBase) (EF3.mul dotB (EF3.mul wBase mu))

theorem m2v2W0LayerShift_canon (eH eV : EF3) (sShift : Nat) (r0 : EF3) (rRest : List EF3) (ws : List Int) :
    (m2v2W0LayerShift eH eV sShift r0 rRest ws).canonical :=
  sc_ef3_add_canon _ _

theorem m2v2W0QuadTerm_canon (r0 mult mu t0 t1 : EF3) (ws8 : List Int) :
    (m2v2W0QuadTerm r0 mult mu t0 t1 ws8).canonical :=
  sc_ef3_add_canon _ _

/-- Bounds on `(shA.1, shA.2)` from `fn39` (`m2v2EvalShiftSpec` with 9 chunks) and `m2v2ShiftLoopSpec 5`. -/
theorem m2v2_shA_bounds {r0 : EF3} (hr0 : r0.canonical) {ws : List Int} (hlen : 10 ≤ ws.length)
    (hws : ∀ w ∈ ws, PackedBound (8 * PNat) w) :
    let c0 := ws.getD 0 0
    let shA := m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)
    PackedBound (8 * PNat + 3 * PNat ^ 2) shA.1 ∧ PackedBound (16 * PNat + 9 * (8 * PNat)) shA.2 := by
  let c0 := ws.getD 0 0
  have hc0B : PackedBound (8 * PNat) c0 := by
    have hgi : c0 = ws[0]'(by omega) := by dsimp [c0]; unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [hgi]; exact hws _ (List.getElem_mem _)
  have hc2B : PackedBound (16 * PNat) (c0 + c0) :=
    (show 8 * PNat + 8 * PNat = 16 * PNat by omega) ▸ sc_packedBound_add hc0B hc0B
  have htakeLen : ((ws.drop 1).take 9).length = 9 := by simp [List.length_take, List.length_drop]; omega
  cases hrev : ((ws.drop 1).take 9).reverse with
  | nil => have := congrArg List.length hrev; simp [htakeLen] at this; omega
  | cons cL rr =>
    dsimp only; unfold m2v2EvalShiftSpec; rw [hrev]; dsimp only
    have hsumAccB : ∀ (ls : List Int) (h0 s0 : Int) (M0 : Nat),
        PackedBound M0 s0 → (∀ w ∈ ls, PackedBound (8 * PNat) w) →
        PackedBound (M0 + ls.length * (8 * PNat)) (m2v2ShiftHornerAcc r0 ls h0 s0).2 := by
      intro ls; induction ls with
      | nil => intro _ _ _ h0 _; simpa [m2v2ShiftHornerAcc] using h0
      | cons x xt ihx =>
        intro h0 s0 M0 hs0 hls
        simp only [m2v2ShiftHornerAcc, List.length_cons]
        have hrec := ihx (mulCol17Pk (colsk r0) (unpack17 h0) + x) (s0 + x) (M0 + 8 * PNat)
          (sc_packedBound_add hs0 (hls x (by simp))) (fun y hy => hls y (by simp [hy]))
        rw [show M0 + 8 * PNat + xt.length * (8 * PNat) = M0 + (xt.length + 1) * (8 * PNat) by rw [Nat.add_mul, Nat.one_mul]; omega] at hrec
        exact hrec
    have hcLB : PackedBound (8 * PNat) cL := hws cL (List.mem_of_mem_drop (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp)))
    have hrrB : ∀ w ∈ rr, PackedBound (8 * PNat) w := fun w hw => hws w (List.mem_of_mem_drop (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp [hw])))
    have hrrLen : rr.length + 1 = 9 := by have := congrArg List.length hrev; simp [htakeLen] at this; omega
    have hsOut := hsumAccB rr cL (c0 + c0 + cL) (16 * PNat + 8 * PNat) (sc_packedBound_add hc2B hcLB) hrrB
    rw [show 16 * PNat + 8 * PNat + rr.length * (8 * PNat) = 16 * PNat + 9 * (8 * PNat) by rw [← hrrLen, Nat.add_mul, Nat.one_mul]; omega] at hsOut
    exact ⟨sc_packedBound_add hc0B (m2v2_mulCol17Pk_packedBound r0 _ hr0 (m2v2_unpack17_canon _)), hsOut⟩

theorem m2v2_shiftLoop5_bounds {rs : List EF3} (hrc : ∀ r ∈ rs, r.canonical)
    {ws : List Int} (hlen : 5 * rs.length ≤ ws.length) (hws : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    {Mv Ms : Nat} {v s : Int} (hv : PackedBound Mv v) (hs : PackedBound Ms s) :
    let res := m2v2ShiftLoopSpec 5 rs ws v s
    PackedBound (Mv + rs.length * (3 * PNat ^ 2)) res.1 ∧
    PackedBound (Ms + rs.length * (5 * (8 * PNat))) res.2 := by
  induction rs generalizing ws v s Mv Ms with
  | nil => simpa [m2v2ShiftLoopSpec] using And.intro hv hs
  | cons r tl ih =>
    simp only [m2v2ShiftLoopSpec, List.length_cons]
    simp only [List.length_cons] at hlen
    have htakeLen : (ws.take 5).length = 5 := by simp [List.length_take]; omega
    have hStepB : PackedBound (Mv + 3 * PNat ^ 2) (m2v2EvalShiftSpec r (ws.take 5) v s).1 ∧
                  PackedBound (Ms + 5 * (8 * PNat)) (m2v2EvalShiftSpec r (ws.take 5) v s).2 := by
      cases hrev : (ws.take 5).reverse with
      | nil => have := congrArg List.length hrev; simp [htakeLen] at this
      | cons cL rr =>
        unfold m2v2EvalShiftSpec; rw [hrev]; dsimp only
        have hsumAccB : ∀ (ls : List Int) (h0 s0 : Int) (M0 : Nat),
            PackedBound M0 s0 → (∀ w ∈ ls, PackedBound (8 * PNat) w) →
            PackedBound (M0 + ls.length * (8 * PNat)) (m2v2ShiftHornerAcc r ls h0 s0).2 := by
          intro ls; induction ls with
          | nil => intro _ _ _ h0 _; simpa [m2v2ShiftHornerAcc] using h0
          | cons x xt ihx =>
            intro h0 s0 M0 hs0 hls
            simp only [m2v2ShiftHornerAcc, List.length_cons]
            have hrec := ihx (mulCol17Pk (colsk r) (unpack17 h0) + x) (s0 + x) (M0 + 8 * PNat)
              (sc_packedBound_add hs0 (hls x (by simp))) (fun y hy => hls y (by simp [hy]))
            rw [show M0 + 8 * PNat + xt.length * (8 * PNat) = M0 + (xt.length + 1) * (8 * PNat) by rw [Nat.add_mul, Nat.one_mul]; omega] at hrec
            exact hrec
        have hcLB : PackedBound (8 * PNat) cL := hws cL (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp))
        have hrrB : ∀ w ∈ rr, PackedBound (8 * PNat) w := fun w hw => hws w (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp [hw]))
        have hrrLen : rr.length + 1 = 5 := by have := congrArg List.length hrev; simp [htakeLen] at this; omega
        have hsOut := hsumAccB rr cL (s + cL) (Ms + 8 * PNat) (sc_packedBound_add hs hcLB) hrrB
        rw [show Ms + 8 * PNat + rr.length * (8 * PNat) = Ms + 5 * (8 * PNat) by rw [← hrrLen, Nat.add_mul, Nat.one_mul]; omega] at hsOut
        exact ⟨sc_packedBound_add hv (m2v2_mulCol17Pk_packedBound r _ (hrc r (by simp)) (m2v2_unpack17_canon _)), hsOut⟩
    have ⟨ih1, ih2⟩ := ih (ws := ws.drop 5) (fun r' hr' => hrc r' (by simp [hr']))
      (by rw [List.length_drop]; omega) (fun w hw => hws w (List.mem_of_mem_drop hw)) hStepB.1 hStepB.2
    rw [show Mv + 3 * PNat ^ 2 + tl.length * (3 * PNat ^ 2) = Mv + (tl.length + 1) * (3 * PNat ^ 2) by rw [Nat.add_mul, Nat.one_mul]; omega] at ih1
    rw [show Ms + 5 * (8 * PNat) + tl.length * (5 * (8 * PNat)) = Ms + (tl.length + 1) * (5 * (8 * PNat)) by rw [Nat.add_mul, Nat.one_mul]; omega] at ih2
    exact ⟨ih1, ih2⟩

/-- Helper relating `fn39` extracted `51 B` chunks from `m2v2Pack51Asc ws` to `ws`. -/
theorem m2v2Pack51Asc_decode51Slice_1_9 {ws : List Int} (hlen : 10 ≤ ws.length)
    (hws : ∀ w ∈ ws, PackedBound (8 * PNat) w) :
    m2v2Decode51Slice ((m2v2Pack51Asc ws).extract 51 510) 9 = (ws.drop 1).take 9 := by
  have hsz : (m2v2Pack51Asc ws).size = 51 * ws.length := m2v2Pack51Asc_size ws
  have hsub : ((m2v2Pack51Asc ws).extract 51 510).size = 459 := by
    rw [ba_size_extract _ 51 510 (by decide)]; omega
  have hEqLen : (m2v2Decode51Slice ((m2v2Pack51Asc ws).extract 51 510) 9).length = ((ws.drop 1).take 9).length := by
    unfold m2v2Decode51Slice; simp [List.length_take]; omega
  apply List.ext_getElem hEqLen
  intro i hi1 hi2
  have hi9 : i < 9 := by unfold m2v2Decode51Slice at hi1; simp at hi1; exact hi1
  unfold m2v2Decode51Slice at hi1 ⊢
  simp only [List.getElem_map, List.getElem_range]
  have hex := ba_extract_extract (m2v2Pack51Asc ws) 51 510 (51 * i) 51 (by omega) (by omega)
  rw [show 51 * i + 51 = 51 * (i + 1) by omega, show 51 + 51 * i = 51 * (i + 1) by omega,
      show 51 * (i + 1) + 51 = 51 * (i + 1 + 1) by omega] at hex
  rw [hex, m2v2Pack51Asc_extract_chunk ws (i + 1) (by omega)]
  have hwB : PackedBound (8 * PNat) (ws.getD (i + 1) 0) := by
    have hgi : ws.getD (i + 1) 0 = ws[i + 1]'(by omega) := by unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [hgi]; exact hws _ (List.getElem_mem _)
  rw [m2v2Pack51_decode hwB]
  simp only [List.getElem_take, List.getElem_drop]
  unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; simp only [Option.getD_some]; congr 1; omega

theorem m2v2Pack51Asc_chunk_decode {ws : List Int} {i : Nat} (hi : i < ws.length)
    (hws : ∀ w ∈ ws, PackedBound (8 * PNat) w) :
    decodeScriptNum ((m2v2Pack51Asc ws).extract (51 * i) (51 * (i + 1))) = ws.getD i 0 := by
  rw [m2v2Pack51Asc_extract_chunk ws i hi]
  have hwB : PackedBound (8 * PNat) (ws.getD i 0) := by
    have hgi : ws.getD i 0 = ws[i]'hi := by unfold List.getD; rw [List.getElem?_eq_getElem hi]; rfl
    rw [hgi]; exact hws _ (List.getElem_mem _)
  exact m2v2Pack51_decode hwB

theorem m2v2Pack51Asc_chunk_pb {ws : List Int} {i : Nat} (hi : i < ws.length)
    (hws : ∀ w ∈ ws, PackedBound (8 * PNat) w) :
    PackedBound (8 * PNat) (decodeScriptNum ((m2v2Pack51Asc ws).extract (51 * i) (51 * (i + 1)))) := by
  rw [m2v2Pack51Asc_chunk_decode hi hws]
  have hgi : ws.getD i 0 = ws[i]'hi := by unfold List.getD; rw [List.getElem?_eq_getElem hi]; rfl
  rw [hgi]; exact hws _ (List.getElem_mem _)

theorem m2v2Pack51Asc_extract_tail {ws : List Int} {k : Nat} (hk : k ≤ ws.length) :
    (m2v2Pack51Asc ws).extract (51 * k) (m2v2Pack51Asc ws).size = m2v2Pack51Asc (ws.drop k) := by
  rw [m2v2Pack51Asc_size ws]; exact m2v2Pack51Asc_extract_drop ws k hk

theorem m2v2_ba_extract_shift (b : ByteArray) (a len c d : Nat) (_hab : a + len ≤ b.size) (hcd : c ≤ d) (hd : d ≤ len) :
    (b.extract a (a + len)).extract c d = b.extract (a + c) (a + d) := by
  have h := ba_extract_extract b a (a + len) c (d - c) (by omega) (by omega)
  rw [show c + (d - c) = d by omega, show a + c + (d - c) = a + d by omega] at h; exact h

/-! ## Section 2: `fn88_phase3_L0` (`ip = 363..444`, GKR4 Layer 0) -/

set_option maxHeartbeats 800000 in
theorem fn88_phase3_L0
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (eq7Asc : List Int) (heqLen : eq7Asc.length = 128)
    (heqB : ∀ w ∈ eq7Asc, PackedBound (8 * PNat) w)
    (eta ep3 blk0 : EF3) (heta : eta.canonical) (hep3 : ep3.canonical) (_hblk0 : blk0.canonical)
    (sAll rAll muAll betaPk : ByteArray) (rest alt : List ByteArray)
    (hsSz : sAll.size = 288) (hrSz : rAll.size = 1008) (hmuSz : muAll.size = 144)
    (hsCan : ∀ j < 12, (decodeEF3_24 (sAll.extract (24 * j) (24 * (j + 1)))).canonical)
    (hrCan : ∀ j < 42, (decodeEF3_24 (rAll.extract (24 * j) (24 * (j + 1)))).canonical)
    (hmuCan : ∀ j < 6, (decodeEF3_24 (muAll.extract (24 * j) (24 * (j + 1)))).canonical) :
    let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
    let ep4 := EF3.mul ep3 eta
    let ep5 := EF3.mul ep4 eta
    let r0 := decodeEF3_24 (rAll.extract 0 24)
    let rRest := m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1
    let blk1_0 := m2v2W0LayerShift ep3 ep4 1 r0 rRest ((eq7Asc.drop 0).take 15)
    let blk3_0 := m2v2W0QuadTerm r0 ep5 (decodeEF3_24 (muAll.extract 0 24))
                    (decodeEF3_24 (sAll.extract 0 24)) (decodeEF3_24 (sAll.extract 24 48))
                    ((eq7Asc.drop 0).take 8)
    RunsTo 2272
      { ops := m2v2FnOps_88, ip := 363, codeSep := cs,
        stack := sAll :: rAll :: muAll :: encodeScriptNum (pack17 ep3) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 444, codeSep := cs,
        stack := encodeScriptNum (pack17 blk3_0) :: sl 8 48 ::
                 sAll.extract 48 288 :: muAll.extract 24 144 ::
                 encodeScriptNum (pack17 ep5) :: encodeScriptNum (pack17 blk1_0) ::
                 rAll.extract 48 1008 :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 15 40 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := w0p3_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk4 := w0p3_lk_n htbl 4 (by decide) (by decide) m2v2FnBody_50 m2v2FnLookup_50
  have hlk5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_5
  have hlk22 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_22
  have hlk26 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_26
  have hlk28 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_28
  have hlk39 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_39
  have hlk43 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_43
  have hlk44 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_44
  let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
  let w015 := (eq7Asc.drop 0).take 15
  let w048 := (eq7Asc.drop 0).take 48
  have hw015Len : w015.length = 15 := by dsimp [w015]; simp [List.length_take, heqLen]
  have hw048Len : w048.length = 48 := by dsimp [w048]; simp [List.length_take, heqLen]
  have hw015B : ∀ w ∈ w015, PackedBound (8 * PNat) w := fun w hw => heqB w (List.mem_of_mem_take hw)
  have hw048B : ∀ w ∈ w048, PackedBound (8 * PNat) w := fun w hw => heqB w (List.mem_of_mem_take hw)
  have hr0Sz : (rAll.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by decide)]; omega
  have hr0C : (decodeEF3_24 (rAll.extract 0 24)).canonical := hrCan 0 (by decide)
  have hrRemSz : (rAll.extract 24 1008).size = 984 := by rw [ba_size_extract _ 24 1008 (by decide)]; omega
  have hrRest0 : (rAll.extract 24 1008).extract 0 24 = rAll.extract 24 48 :=
    m2v2_ba_extract_shift rAll 24 984 0 24 (by omega) (by decide) (by decide)
  have hrRest1 : (rAll.extract 24 1008).extract 24 984 = rAll.extract 48 1008 :=
    m2v2_ba_extract_shift rAll 24 984 24 984 (by omega) (by decide) (by decide)
  have hrRestSz : (rAll.extract 24 48).size = 24 := by rw [ba_size_extract _ 24 48 (by decide)]; omega
  have hrRestC : ∀ j < 1, (decodeEF3_24 ((rAll.extract 24 48).extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    have h0j : j = 0 := by omega
    subst h0j
    have h0 := m2v2_ba_extract_shift rAll 24 24 0 24 (by omega) (by decide) (by decide)
    exact h0.symm ▸ hrCan 1 (by decide)
  let r0 := decodeEF3_24 (rAll.extract 0 24)
  let c0 := w015.getD 0 0
  let shA := m2v2EvalShiftSpec r0 ((w015.drop 1).take 9) c0 (c0 + c0)
  have hshA_dec : m2v2EvalShiftSpec r0 (m2v2Decode51Slice ((sl 0 15).extract 51 510) 9)
      (decodeScriptNum ((sl 0 15).extract 0 51))
      (decodeScriptNum ((sl 0 15).extract 0 51) + decodeScriptNum ((sl 0 15).extract 0 51)) = shA := by
    have h0 := m2v2Pack51Asc_chunk_decode (ws := w015) (i := 0) (by omega) hw015B
    have h1 := m2v2Pack51Asc_decode51Slice_1_9 (ws := w015) (by omega) hw015B
    dsimp only [sl, w015, shA, c0] at *; rw [h0, h1]
  have hsl015Tail : (sl 0 15).extract 510 (sl 0 15).size = m2v2Pack51Asc (w015.drop 10) :=
    m2v2Pack51Asc_extract_tail (ws := w015) (k := 10) (by omega)
  have hsl048Tail : (sl 0 48).extract 408 (sl 0 48).size = sl 8 48 := by
    have h := m2v2Pack51Asc_extract_tail (ws := w048) (k := 8) (by omega)
    have hd : w048.drop 8 = (eq7Asc.drop 8).take 40 := by dsimp [w048]; rw [List.drop_take, List.drop_zero]
    rw [hd] at h; exact h
  -- Part A: ip = 363..375 (12 ops, cost 607)
  have hA : RunsTo 607
      { ops := m2v2FnOps_88, ip := 363, codeSep := cs,
        stack := sAll :: rAll :: muAll :: encodeScriptNum (pack17 ep3) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 375, codeSep := cs,
        stack := rAll.extract 24 48 :: encodeScriptNum shA.1 :: encodeScriptNum shA.2 :: m2v2Pack51Asc (w015.drop 10) ::
                 rAll.extract 48 1008 :: rAll.extract 0 24 ::
                 ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
                 sAll :: muAll :: encodeScriptNum (pack17 ep3) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+595)+0))))))))))) = 607)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 3 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 4 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 5 (by decide)) (by decide) (by decide)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 6 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 7 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 8 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 9 (by decide)) (fitsNum_small 24 (by decide)) (by omega); rw [hrSz]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 10 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 11 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    rw [hrRemSz, hrRest0, hrRest1]
    apply rt_smallInt 16 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 12 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn39_W0_SHIFT_BLOCK_BB hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 14 (by decide))
      hlk39 decode_m2v2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, 16, rAll.extract 48 1008, rAll.extract 24 48, rAll.extract 0 24,
        sl 0 15, _, _, by decide,
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen],
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen],
        hr0Sz, hr0C,
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := w015) (by omega) hw015B,
        rfl, rfl, rfl⟩
    rw [hshA_dec, hsl015Tail]
    exact runsTo_refl _
  -- Part B: ip = 375..386 (shift loop k=5, n=1, cost 363)
  have ⟨hshAV, hshAS⟩ := m2v2_shA_bounds (ws := w015) hr0C (by omega) hw015B
  have hB := fn88_shift_loop (ops := m2v2FnOps_88) (ip0 := 375) tx idx cfg hcfg fn htbl cs ctrl hact
    5 (by decide) (ByteArray.mk #[0xff, 0x00]) m2v2_w0_enc_255 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c9 15 (by decide)) (fn88_op_c9 16 (by decide)) (fn88_op_c9 17 (by decide))
    (fn88_op_c9 18 (by decide)) (fn88_op_c9 19 (by decide)) (fn88_op_c9 20 (by decide))
    (fn88_op_c9 21 (by decide)) (fn88_op_c9 22 (by decide)) (fn88_op_c9 23 (by decide))
    (fn88_op_c9 24 (by decide)) (fn88_op_c9 25 (by decide))
    1 (8 * PNat + 3 * PNat ^ 2) (16 * PNat + 9 * (8 * PNat)) (by decide) (by decide)
    (rAll.extract 24 48) hrRestSz hrRestC (w015.drop 10)
    (by simp [List.length_drop, hw015Len]) (by simp [List.length_drop, hw015Len])
    (fun w hw => hw015B w (List.mem_of_mem_drop hw))
    shA.1 shA.2 hshAV (by unfold PNat; decide) hshAS (by unfold PNat; decide)
    (rAll.extract 48 1008 :: rAll.extract 0 24 ::
     ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
     sAll :: muAll :: encodeScriptNum (pack17 ep3) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 ::
     betaPk :: encodeScriptNum (pack17 eta) :: rest) alt
  let shB := m2v2ShiftLoopSpec 5 (m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1) (w015.drop 10) shA.1 shA.2
  have ⟨hshBV, hshBS⟩ := m2v2_shiftLoop5_bounds
    (rs := m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1) (ws := w015.drop 10)
    (by intro r hr; unfold m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; simpa using hrRestC j hj)
    (by unfold m2v2DecodeEF3Slice; simp [List.length_drop, hw015Len])
    (fun w hw => hw015B w (List.mem_of_mem_drop hw)) hshAV hshAS
  have hshBV128 : PackedBound (128 * 256 ^ 16) shB.1 := by
    have hl : (m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1).length = 1 := by unfold m2v2DecodeEF3Slice; simp
    rw [hl] at hshBV; exact packedBound_mono (by unfold PNat; decide) hshBV
  have hshBS128 : PackedBound (128 * 256 ^ 16) shB.2 := by
    have hl : (m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1).length = 1 := by unfold m2v2DecodeEF3Slice; simp
    rw [hl] at hshBS; exact packedBound_mono (by unfold PNat; decide) hshBS
  -- Part C: ip = 386..444 (58 ops, cost 1227)
  let ep4 := EF3.mul ep3 eta
  let ep5 := EF3.mul ep4 eta
  let blk1_0 := m2v2W0LayerShift ep3 ep4 1 r0 (m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1) w015
  let p1 := m2v2MulUnredPk (pack17 (unpack17 shB.2)) (pack17 (EF3.scale ep3 2))
  let p2 := m2v2MulUnredPk (pack17 (unpack17 shB.1)) (pack17 ep4)
  have ⟨hp1B, hp1U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_unpack17_canon shB.2))
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_ef3_scale_canon ep3 2))
  have ⟨hp2B, hp2U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_unpack17_canon shB.1))
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound ep4 (sc_ef3_mul_canon _ _))
  have h0B : PackedBound 1 (0 : Int) := ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩
  have h15le : 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h16le : 1 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h31le : 1 + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have huBlk1 : unpack17 (0 + p1 + p2) = blk1_0 := by
    rw [Int.zero_add, m2v2_unpack17_add hp1B hp2B (by omega), hp1U, hp2U,
        sc_unpack17_pack17 (m2v2_unpack17_canon _), sc_unpack17_pack17 (m2v2_ef3_scale_canon _ _),
        sc_unpack17_pack17 (m2v2_unpack17_canon _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
    rfl
  let q0 := EF3.mul r0 (EF3.oneMinus r0)
  let negP := EF3.sub EF3.zero (EF3.mul q0 ep5)
  let gL := decodeEF3_24 (muAll.extract 0 24)
  let t0 := decodeEF3_24 (sAll.extract 0 24)
  let t1 := decodeEF3_24 (sAll.extract 24 48)
  let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
  let w1 := EF3.mul t0 (EF3.oneMinus t1)
  let w2 := EF3.mul (EF3.oneMinus t0) t1
  let w3 := EF3.mul t0 t1
  let cs8 := fun i => unpack17 (w048.getD i 0)
  let dotA := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs8 0) w0))
              (EF3.mul (cs8 1) w1)) (EF3.mul (cs8 2) w2)) (EF3.mul (cs8 3) w3)
  let dotB3 := 0 + pack17 (EF3.mul (cs8 4) w0) + pack17 (EF3.mul (cs8 5) w1) + pack17 (EF3.mul (cs8 6) w2)
  let p7 := pack17 (EF3.mul (cs8 7) w3)
  have hdB3B : PackedBound (1 + PNat + PNat + PNat) dotB3 :=
    sc_packedBound_add (sc_packedBound_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
      (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))
  have hp7B : PackedBound PNat p7 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hdB4B : PackedBound (1 + PNat + PNat + PNat + PNat) (dotB3 + p7) := sc_packedBound_add hdB3B hp7B
  have h4Ple : 1 + PNat + PNat + PNat + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have huDotB : unpack17 (dotB3 + p7) =
      EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs8 4) w0))
              (EF3.mul (cs8 5) w1)) (EF3.mul (cs8 6) w2)) (EF3.mul (cs8 7) w3) := by
    have h1 : 1 + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h2 : 1 + PNat + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h3 : 1 + PNat + PNat + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h4 : 1 + PNat + PNat + PNat + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    rw [m2v2_unpack17_add hdB3B hp7B h4,
        m2v2_unpack17_add (sc_packedBound_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h3,
        m2v2_unpack17_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h2,
        m2v2_unpack17_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h1,
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _),
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
    have hu0 : unpack17 0 = EF3.zero := by unfold unpack17 EF3.zero; decide
    rw [hu0]
  have hblk3Eq : EF3.add (EF3.add EF3.zero (EF3.mul dotA negP)) (EF3.mul (unpack17 (dotB3 + p7)) (EF3.mul negP gL)) =
      m2v2W0QuadTerm r0 ep5 gL t0 t1 ((eq7Asc.drop 0).take 8) := by
    rw [huDotB, m2v2_ef3_zero_add (sc_ef3_mul_canon _ _)]
    have hcs8Eq : ∀ i < 8, cs8 i = unpack17 (((eq7Asc.drop 0).take 8).getD i 0) := fun i hi => by
      dsimp [cs8, w048]; unfold List.getD; rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hi]
    dsimp only [m2v2W0QuadTerm, dotA, negP, q0, w0, w1, w2, w3]
    rw [hcs8Eq 0 (by decide), hcs8Eq 1 (by decide), hcs8Eq 2 (by decide), hcs8Eq 3 (by decide),
        hcs8Eq 4 (by decide), hcs8Eq 5 (by decide), hcs8Eq 6 (by decide), hcs8Eq 7 (by decide)]
  have hC1 : RunsTo 224
      { ops := m2v2FnOps_88, ip := 386, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum shB.1 :: encodeScriptNum shB.2 :: m2v2Pack51Asc ((w015.drop 10).drop (5 * 1)) ::
                 rAll.extract 48 1008 :: rAll.extract 0 24 ::
                 ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
                 sAll :: muAll :: encodeScriptNum (pack17 ep3) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 416, codeSep := cs,
        stack := encodeScriptNum (pack17 ep5) :: encodeScriptNum (pack17 blk1_0) ::
                 rAll.extract 48 1008 :: rAll.extract 0 24 ::
                 ByteArray.empty :: ByteArray.empty ::
                 sAll :: muAll :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+((1+23)+(1+(1+(1+(1+((1+80)+(1+(1+(1+(1+(1+(1+(1+((1+23)+(1+(1+(1+(1+((1+34)+0))))))))))))))))))))))))))))) = 224)
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 26 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 27 (by decide))
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 28 (by decide))
    apply rt_smallInt 9 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 29 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 30 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 31 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_19]
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 32 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 33 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 34 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, ep3, eta, _, hep3, heta, rfl, rfl⟩
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 35 (by decide))
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 36 (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 37 (by decide))
      hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, shB.2, _, hshBS128, rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 38 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 39 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 0 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn22_LSHIFT_CANON_MULEU_PAIR hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 2 (by decide))
      hlk22 decode_m2v2FnBody_22 ⟨hcfg, htbl, rfl, rfl, rfl, 1, PNat, pack17 ep3, shB.1, unpack17 shB.2, ep4, _,
        by decide, pack17_packedBound ep3 hep3, by unfold PNat; decide, m2v2_unpack17_canon _, sc_ef3_mul_canon _ _, hshBV128, rfl, rfl⟩
    rw [sc_unpack17_pack17 hep3]
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 3 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 4 (by decide)) (fitsNum_small 7 (by decide)) rfl
    rw [show ByteArray.empty = encodeScriptNum (0 : Int) from rfl]
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 5 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 6 (by decide))
      (packedBound_fitsNum (by decide) h0B) (packedBound_fitsNum h15le hp1B)
      (packedBound_fitsNum h16le (sc_packedBound_add h0B hp1B))
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 7 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 8 (by decide))
      (packedBound_fitsNum h16le (sc_packedBound_add h0B hp1B)) (packedBound_fitsNum h15le hp2B)
      (packedBound_fitsNum h31le (sc_packedBound_add (sc_packedBound_add h0B hp1B) hp2B))
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 9 (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 10 (by decide))
      hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, 0 + p1 + p2, _,
        packedBound_mono h31le (sc_packedBound_add (sc_packedBound_add h0B hp1B) hp2B), rfl, rfl⟩
    rw [huBlk1]
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 11 (by decide))
    apply rt_smallInt 16 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 12 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 13 (by decide)) (fitsNum_small 16 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 15 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, ep4, eta, _, sc_ef3_mul_canon _ _, heta, rfl, rfl⟩
    exact runsTo_refl _
  have hC2 : RunsTo 1078
      { ops := m2v2FnOps_88, ip := 416, codeSep := cs,
        stack := encodeScriptNum (pack17 ep5) :: encodeScriptNum (pack17 blk1_0) ::
                 rAll.extract 48 1008 :: rAll.extract 0 24 ::
                 ByteArray.empty :: ByteArray.empty ::
                 sAll :: muAll :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 444, codeSep := cs,
        stack := encodeScriptNum (pack17 (m2v2W0QuadTerm r0 ep5 gL t0 t1 ((eq7Asc.drop 0).take 8))) :: sl 8 48 ::
                 sAll.extract 48 288 :: muAll.extract 24 144 ::
                 encodeScriptNum (pack17 ep5) :: encodeScriptNum (pack17 blk1_0) ::
                 rAll.extract 48 1008 :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 15 40 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+((1+30)+(1+(1+((1+31)+(1+((1+34)+(1+(1+(1+((1+223)+(1+((1+212)+(1+(1+(1+(1+(1+(1+((1+405)+(1+((1+34)+(1+(1+(1+((1+81)+0))))))))))))))))))))))))))) = 1078)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 16 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 17 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 18 (by decide))
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 19 (by decide))
      hlk4 decode_m2v2FnBody_50 ⟨hcfg, rfl, rfl, rfl, rAll.extract 0 24, _, hr0Sz, hr0C, rfl, rfl⟩
    apply rt_dup hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 20 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 22 (by decide))
      hlk5 decode_m2v2FnBody_5 ⟨hcfg, htbl, rfl, rfl, rfl, r0, _, hr0C, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 24 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, r0, EF3.oneMinus r0, _, hr0C, m2v2_ef3_oneMinus_canon _, rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 25 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 26 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn43_W0_PREFIX_BF hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 28 (by decide))
      hlk43 decode_m2v2FnBody_43 ⟨hcfg, htbl, rfl, rfl, rfl, ep5, q0,
        encodeScriptNum (pack17 ep5), encodeScriptNum (pack17 blk1_0), rAll.extract 48 1008, ByteArray.empty, ByteArray.empty,
        sAll, muAll, _, sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, by omega, by omega,
        hmuCan 0 (by decide), hsCan 0 (by decide), hsCan 1 (by decide), rfl, rfl⟩
    rw [hsSz, hmuSz]
    have ⟨homT0B, homT0U⟩ := m2v2_pb_oneMinus_unred t0 (hsCan 0 (by decide))
    have h2le : 2 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 29 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn28_EQ2_EXPAND_TOALT hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 30 (by decide))
      hlk28 decode_m2v2FnBody_28 ⟨hcfg, htbl, rfl, rfl, P_PACKED + 1 - pack17 t0, t1, t0, _,
        packedBound_mono h2le homT0B, hsCan 1 (by decide), hsCan 0 (by decide), rfl, rfl, rfl⟩
    rw [homT0U]
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 31 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 32 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 33 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 34 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (0 : Int) from rfl]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 35 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_19]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 36 (by decide)) (by decide) (by decide)
    have h0EqPack : ByteArray.empty = encodeScriptNum (pack17 EF3.zero) := by unfold pack17 EF3.zero; decide
    -- Note: at depth 13 in sin is blk3 = ByteArray.empty = encodeScriptNum (pack17 EF3.zero)
    -- and at depth 19 in (0 :: w0 :: w1 :: w2 :: w3 :: ... :: rest) is sl 0 48!
    have hZeroPk : encodeScriptNum (pack17 EF3.zero) = ByteArray.empty := h0EqPack.symm
    apply rt_invoke cert_m2v2_fn44_DOT_BLOCK_C0 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 37 (by decide))
      hlk44 decode_m2v2FnBody_44 ⟨hcfg, htbl, rfl, rfl, rfl, 19, 1, 0, w0, w1, w2, w3, negP, EF3.zero,
        sAll.extract 48 288, encodeScriptNum (pack17 (EF3.mul negP gL)), muAll.extract 24 144,
        encodeScriptNum (pack17 ep5), encodeScriptNum (pack17 blk1_0), rAll.extract 48 1008, sl 0 48,
        encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
          sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 ::
          betaPk :: encodeScriptNum (pack17 eta) :: rest,
        encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
          sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 15 40 ::
          betaPk :: encodeScriptNum (pack17 eta) :: rest, by decide,
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen],
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen],
        h0B, by unfold PNat; decide,
        sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _,
        m2v2_ef3_sub_canon _ _, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := w048) (by omega) hw048B,
        rfl, by rw [hZeroPk]; rfl, rfl⟩
    have hcEq : ∀ i < 8, decodeScriptNum ((sl 0 48).extract (51 * i) (51 * (i + 1))) = w048.getD i 0 :=
      fun i hi => m2v2Pack51Asc_chunk_decode (ws := w048) (by omega) hw048B
    dsimp only
    rw [hcEq 0 (by decide), hcEq 1 (by decide), hcEq 2 (by decide), hcEq 3 (by decide),
        hcEq 4 (by decide), hcEq 5 (by decide), hcEq 6 (by decide), hcEq 7 (by decide),
        hsl048Tail, show unpack17 0 = EF3.zero by unfold unpack17 EF3.zero; decide]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 38 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c10 39 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 8, 1, w048.getD 7 0, pack17 w3, _,
        by decide, by decide, by decide,
        by have hgi : w048.getD 7 0 = w048[7]'(by omega) := by unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
           rw [hgi]; exact hw048B _ (List.getElem_mem _),
        (Nat.one_mul PNat).symm ▸ pack17_packedBound w3 (sc_ef3_mul_canon _ _), rfl, rfl⟩
    rw [sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 0 (by decide))
      (packedBound_fitsNum (by unfold PNat; decide) hdB3B) (packedBound_fitsNum (by unfold PNat; decide) hp7B)
      (packedBound_fitsNum h4Ple hdB4B)
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 1 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn26_W0_FIN_AE hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 3 (by decide))
      hlk26 decode_m2v2FnBody_26 ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add EF3.zero (EF3.mul dotA negP), EF3.mul negP gL, dotB3 + p7,
        sl 8 48, encodeScriptNum (pack17 w0), encodeScriptNum (pack17 w1), encodeScriptNum (pack17 w2), encodeScriptNum (pack17 w3),
        sAll.extract 48 288, muAll.extract 24 144, encodeScriptNum (pack17 negP), _,
        sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, packedBound_mono h4Ple hdB4B, rfl, rfl⟩
    rw [hblk3Eq]
    exact runsTo_refl _
  exact rt_cast_cost (rfl : 607 + (1 + 1 * (142 + 55 * (5 - 1))) + (224 + 1078) = 2272)
    (runsTo_trans (runsTo_trans hA hB) (runsTo_trans hC1 hC2))

/-! ## Section 3: Generic 30-op Step for GKR4 Layers 1, 2, 3 (`ip = 448..538`) -/

set_option maxHeartbeats 800000 in
theorem fn88_phase3_L123_core {ip0 : Nat}
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (nRest : Nat) (hn1 : 1 ≤ nRest) (hnMax : nRest ≤ 11)
    (rBytesEnc : ByteArray) (hrBytesEnc : rBytesEnc = encodeScriptNum (Int.ofNat (24 * nRest)))
    (hrBytesMin : isMinimalPush (if 24 * nRest ≤ 127 then .direct 1 else .direct 2) rBytesEnc = true)
    (hrBytesSz : rBytesEnc.data.size ≤ 10000)
    (roll39 : Nat) (hroll39_1 : 1 ≤ roll39) (hroll39_16 : roll39 ≤ 16)
    (k16 : Nat) (hk16_1 : 1 ≤ k16) (hk16_20 : k16 ≤ 20)
    (k16Enc : ByteArray) (hk16Enc : k16 > 16 → k16Enc = encodeScriptNum (Int.ofNat k16) ∧ isMinimalPush (.direct 1) k16Enc = true ∧ k16Enc.data.size ≤ 10000)
    (sShift : Nat) (_hs1 : 1 ≤ sShift) (hs16 : sShift ≤ 16)
    (k24 : Nat) (hk24_1 : 1 ≤ k24) (hk24_16 : k24 ≤ 16)
    (hip : ip0 + 30 ≤ m2v2FnOps_88.size)
    (h0 : m2v2FnOps_88[ip0]'(by omega) = .push (if 24 * nRest ≤ 127 then .direct 1 else .direct 2) rBytesEnc)
    (h1 : m2v2FnOps_88[ip0 + 1]'(by omega) = .opSplit)
    (h2 : m2v2FnOps_88[ip0 + 2]'(by omega) = .opSmallInt roll39)
    (h3 : m2v2FnOps_88[ip0 + 3]'(by omega) = .push (.direct 1) (ByteArray.mk #[0xbb]))
    (h4 : m2v2FnOps_88[ip0 + 4]'(by omega) = .opInvoke)
    (h5 : m2v2FnOps_88[ip0 + 5]'(by omega) = .opBegin)
    (h6 : m2v2FnOps_88[ip0 + 6]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x18]))
    (h7 : m2v2FnOps_88[ip0 + 7]'(by omega) = .opSplit)
    (h8 : m2v2FnOps_88[ip0 + 8]'(by omega) = .opToAltStack)
    (h9 : m2v2FnOps_88[ip0 + 9]'(by omega) = .push (.direct 2) (ByteArray.mk #[0xff, 0x00]))
    (h10 : m2v2FnOps_88[ip0 + 10]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x33]))
    (h11 : m2v2FnOps_88[ip0 + 11]'(by omega) = .opInvoke)
    (h12 : m2v2FnOps_88[ip0 + 12]'(by omega) = .opFromAltStack)
    (h13 : m2v2FnOps_88[ip0 + 13]'(by omega) = .opSize)
    (h14 : m2v2FnOps_88[ip0 + 14]'(by omega) = .opNot)
    (h15 : m2v2FnOps_88[ip0 + 15]'(by omega) = .opUntil)
    (h16 : m2v2FnOps_88[ip0 + 16]'(by omega) = .opDrop)
    (h17 : m2v2FnOps_88[ip0 + 17]'(by omega) = .opRot)
    (h18 : m2v2FnOps_88[ip0 + 18]'(by omega) = .opDrop)
    (h19 : m2v2FnOps_88[ip0 + 19]'(by omega) = .opSmallInt 8)
    (h20 : m2v2FnOps_88[ip0 + 20]'(by omega) = .opPick)
    (h21 : m2v2FnOps_88[ip0 + 21]'(by omega) = if k16 ≤ 16 then .opSmallInt k16 else .push (.direct 1) k16Enc)
    (h22 : m2v2FnOps_88[ip0 + 22]'(by omega) = .push (.direct 1) (ByteArray.mk #[0xa4]))
    (h23 : m2v2FnOps_88[ip0 + 23]'(by omega) = .opInvoke)
    (h24 : m2v2FnOps_88[ip0 + 24]'(by omega) = .opSmallInt sShift)
    (h25 : m2v2FnOps_88[ip0 + 25]'(by omega) = .push (.direct 1) (ByteArray.mk #[0xb4]))
    (h26 : m2v2FnOps_88[ip0 + 26]'(by omega) = .opInvoke)
    (h27 : m2v2FnOps_88[ip0 + 27]'(by omega) = .opSmallInt k24)
    (h28 : m2v2FnOps_88[ip0 + 28]'(by omega) = .push (.direct 1) (ByteArray.mk #[0xac]))
    (h29 : m2v2FnOps_88[ip0 + 29]'(by omega) = .opInvoke)
    (rRem r0Bytes : ByteArray) (hrRemSz : 24 * nRest + 24 ≤ rRem.size)
    (hr0Sz : r0Bytes.size = 24) (hr0C : (decodeEF3_24 r0Bytes).canonical)
    (hrRestC : ∀ j < nRest, (decodeEF3_24 ((rRem.extract 0 (24 * nRest)).extract (24 * j) (24 * (j + 1)))).canonical)
    (blk3 ep blk1 eta : EF3) (hblk3 : blk3.canonical) (hep : ep.canonical) (hblk1 : blk1.canonical) (heta : eta.canonical)
    (qVecWs : List Int) (hqVecLen : 8 ≤ qVecWs.length) (hqVecMax : qVecWs.length ≤ 100)
    (hqVecB : ∀ w ∈ qVecWs, PackedBound (8 * PNat) w)
    (sCur muCur : ByteArray) (hsCurSz : 48 ≤ sCur.size) (hmuCurSz : 24 ≤ muCur.size)
    (hs0C : (decodeEF3_24 (sCur.extract 0 24)).canonical)
    (hs1C : (decodeEF3_24 (sCur.extract 24 48)).canonical)
    (hmu0C : (decodeEF3_24 (muCur.extract 0 24)).canonical)
    (ws : List Int) (hwsLen : ws.length = 10 + 5 * nRest) (hwsB : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    (tail afterRoll : List ByteArray)
    (hroll : removeAt roll39
      (rRem.extract (24 * nRest) rRem.size :: rRem.extract 0 (24 * nRest) :: r0Bytes ::
       encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
       encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: tail) =
      some (m2v2Pack51Asc ws,
        rRem.extract (24 * nRest) rRem.size :: rRem.extract 0 (24 * nRest) :: r0Bytes ::
        encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
        encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll))
    (hpick16 :
      (encodeScriptNum (pack17 ep) ::
       encodeScriptNum (m2v2ShiftLoopSpec 5 (m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest) (ws.drop 10)
         (m2v2EvalShiftSpec (decodeEF3_24 r0Bytes) ((ws.drop 1).take 9) (ws.getD 0 0) (ws.getD 0 0 + ws.getD 0 0)).1
         (m2v2EvalShiftSpec (decodeEF3_24 r0Bytes) ((ws.drop 1).take 9) (ws.getD 0 0) (ws.getD 0 0 + ws.getD 0 0)).2).1 ::
       encodeScriptNum (m2v2ShiftLoopSpec 5 (m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest) (ws.drop 10)
         (m2v2EvalShiftSpec (decodeEF3_24 r0Bytes) ((ws.drop 1).take 9) (ws.getD 0 0) (ws.getD 0 0 + ws.getD 0 0)).1
         (m2v2EvalShiftSpec (decodeEF3_24 r0Bytes) ((ws.drop 1).take 9) (ws.getD 0 0) (ws.getD 0 0 + ws.getD 0 0)).2).2 ::
       rRem.extract (24 * nRest) rRem.size :: r0Bytes ::
       encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
       encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll)[k16]? =
      some (encodeScriptNum (pack17 eta)))
    (hpick24 :
      (encodeScriptNum (pack17 (EF3.mul ep eta)) ::
       encodeScriptNum (pack17 (EF3.add blk1 (m2v2W0LayerShift ep (EF3.mul ep eta) sShift (decodeEF3_24 r0Bytes)
         (m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest) ws))) ::
       rRem.extract (24 * nRest) rRem.size :: r0Bytes ::
       encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur :: afterRoll)[k24]? =
      some (encodeScriptNum (pack17 eta)))
    (alt : List ByteArray) :
    let r0 := decodeEF3_24 r0Bytes
    let rRest := m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest
    let ep1 := EF3.mul ep eta
    let ep2 := EF3.mul ep1 eta
    let blk1' := EF3.add blk1 (m2v2W0LayerShift ep ep1 sShift r0 rRest ws)
    let blk3' := EF3.add blk3 (m2v2W0QuadTerm r0 ep2 (decodeEF3_24 (muCur.extract 0 24))
                   (decodeEF3_24 (sCur.extract 0 24)) (decodeEF3_24 (sCur.extract 24 48)) (qVecWs.take 8))
    let rNext := rRem.extract (24 * nRest) rRem.size
    RunsTo (1917 + nRest * 362)
      { ops := m2v2FnOps_88, ip := ip0, codeSep := cs,
        stack := rRem :: r0Bytes :: encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
                 encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := ip0 + 30, codeSep := cs,
        stack := rNext.extract 24 rNext.size :: rNext.extract 0 24 ::
                 encodeScriptNum (pack17 blk3') :: m2v2Pack51Asc (qVecWs.drop 8) ::
                 sCur.extract 48 sCur.size :: muCur.extract 24 muCur.size ::
                 encodeScriptNum (pack17 ep2) :: encodeScriptNum (pack17 blk1') :: afterRoll,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_16
  have hlk24 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_24
  have hlk32 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_32
  have hlk39 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_39
  let r0 := decodeEF3_24 r0Bytes
  let c0 := ws.getD 0 0
  let shA := m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)
  have hshA_dec : m2v2EvalShiftSpec r0 (m2v2Decode51Slice ((m2v2Pack51Asc ws).extract 51 510) 9)
      (decodeScriptNum ((m2v2Pack51Asc ws).extract 0 51))
      (decodeScriptNum ((m2v2Pack51Asc ws).extract 0 51) + decodeScriptNum ((m2v2Pack51Asc ws).extract 0 51)) = shA := by
    rw [m2v2Pack51Asc_chunk_decode (ws := ws) (i := 0) (by omega) hwsB,
        m2v2Pack51Asc_decode51Slice_1_9 (ws := ws) (by omega) hwsB]
  have hPre : RunsTo 600
      { ops := m2v2FnOps_88, ip := ip0, codeSep := cs,
        stack := rRem :: r0Bytes :: encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
                 encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := ip0 + 5, codeSep := cs,
        stack := rRem.extract 0 (24 * nRest) :: encodeScriptNum shA.1 :: encodeScriptNum shA.2 ::
                 m2v2Pack51Asc (ws.drop 10) :: rRem.extract (24 * nRest) rRem.size :: r0Bytes ::
                 encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
                 encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+595)+0)))) = 600)
    apply rt_push _ rBytesEnc hcfg hact (by omega) h0 hrBytesMin hrBytesSz
    rw [hrBytesEnc]
    apply rt_split hcfg hact (by omega) h1 (fitsNum_small (24 * nRest) (by omega)) (by omega)
    apply rt_smallInt roll39 hact (by omega) h2
    apply rt_push (.direct 1) _ hcfg hact (by omega) h3 (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn39_W0_SHIFT_BLOCK_BB hact (by omega) h4
      hlk39 decode_m2v2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, roll39,
        rRem.extract (24 * nRest) rRem.size, rRem.extract 0 (24 * nRest), r0Bytes,
        m2v2Pack51Asc ws, _,
        encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
          encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll, by omega,
        by rw [m2v2Pack51Asc_size]; omega, by rw [m2v2Pack51Asc_size]; omega,
        hr0Sz, hr0C,
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := ws) (by omega) hwsB,
        hroll, rfl, rfl⟩
    rw [hshA_dec, m2v2Pack51Asc_extract_tail (ws := ws) (k := 10) (by omega)]
    exact runsTo_refl _
  have ⟨hshAV, hshAS⟩ := m2v2_shA_bounds (ws := ws) hr0C (by omega) hwsB
  have hLoop := fn88_shift_loop (ops := m2v2FnOps_88) (ip0 := ip0 + 5) tx idx cfg hcfg fn htbl cs ctrl hact
    5 (by decide) (ByteArray.mk #[0xff, 0x00]) m2v2_w0_enc_255 (by decide) (by decide)
    (by omega) h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    nRest (8 * PNat + 3 * PNat ^ 2) (16 * PNat + 9 * (8 * PNat)) hn1 (Nat.le_trans hnMax (by decide))
    (rRem.extract 0 (24 * nRest)) (by rw [ba_size_extract _ 0 (24 * nRest) (by omega)]; omega) hrRestC
    (ws.drop 10) (by rw [List.length_drop, hwsLen]; omega) (by rw [List.length_drop, hwsLen]; omega)
    (fun w hw => hwsB w (List.mem_of_mem_drop hw))
    shA.1 shA.2 hshAV (by have : nRest * (3 * PNat ^ 2) ≤ 11 * (3 * PNat ^ 2) := Nat.mul_le_mul_right _ hnMax; have hlim : 8 * PNat + 3 * PNat ^ 2 + 11 * (3 * PNat ^ 2) ≤ 128 * 256 ^ 16 := by { unfold PNat; decide }; omega)
    hshAS (by have : nRest * (5 * (8 * PNat)) ≤ 11 * (5 * (8 * PNat)) := Nat.mul_le_mul_right _ hnMax; have hlim : 16 * PNat + 9 * (8 * PNat) + 11 * (5 * (8 * PNat)) ≤ 128 * 256 ^ 16 := by { unfold PNat; decide }; omega)
    (rRem.extract (24 * nRest) rRem.size :: r0Bytes ::
     encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
     encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll) alt
  let shB := m2v2ShiftLoopSpec 5 (m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest) (ws.drop 10) shA.1 shA.2
  have ⟨hshBV, hshBS⟩ := m2v2_shiftLoop5_bounds
    (rs := m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest) (ws := ws.drop 10)
    (by intro r hr; unfold m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; simpa using hrRestC j hj)
    (by unfold m2v2DecodeEF3Slice; simp [List.length_drop, hwsLen])
    (fun w hw => hwsB w (List.mem_of_mem_drop hw)) hshAV hshAS
  have hshLen : (m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest).length = nRest := by unfold m2v2DecodeEF3Slice; simp
  rw [hshLen] at hshBV hshBS
  have hshBV128 : PackedBound (128 * 256 ^ 16) shB.1 := packedBound_mono
    (by have : nRest * (3 * PNat ^ 2) ≤ 11 * (3 * PNat ^ 2) := Nat.mul_le_mul_right _ hnMax
        have hlim : 8 * PNat + 3 * PNat ^ 2 + 11 * (3 * PNat ^ 2) ≤ 128 * 256 ^ 16 := by unfold PNat; decide
        omega) hshBV
  have hshBS128 : PackedBound (128 * 256 ^ 16) shB.2 := packedBound_mono
    (by have : nRest * (5 * (8 * PNat)) ≤ 11 * (5 * (8 * PNat)) := Nat.mul_le_mul_right _ hnMax
        have hlim : 16 * PNat + 9 * (8 * PNat) + 11 * (5 * (8 * PNat)) ≤ 128 * 256 ^ 16 := by unfold PNat; decide
        omega) hshBS
  let ep1 := EF3.mul ep eta
  let ep2 := EF3.mul ep1 eta
  let blk1' := EF3.add blk1 (m2v2W0LayerShift ep ep1 sShift r0 (m2v2DecodeEF3Slice (rRem.extract 0 (24 * nRest)) 0 nRest) ws)
  let blk3' := EF3.add blk3 (m2v2W0QuadTerm r0 ep2 (decodeEF3_24 (muCur.extract 0 24))
                 (decodeEF3_24 (sCur.extract 0 24)) (decodeEF3_24 (sCur.extract 24 48)) (qVecWs.take 8))
  let rNext := rRem.extract (24 * nRest) rRem.size
  have hPost : RunsTo 1316
      { ops := m2v2FnOps_88, ip := ip0 + 16, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum shB.1 :: encodeScriptNum shB.2 ::
                 m2v2Pack51Asc ((ws.drop 10).drop (5 * nRest)) :: rNext :: r0Bytes ::
                 encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
                 encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := ip0 + 30, codeSep := cs,
        stack := rNext.extract 24 rNext.size :: rNext.extract 0 24 ::
                 encodeScriptNum (pack17 blk3') :: m2v2Pack51Asc (qVecWs.drop 8) ::
                 sCur.extract 48 sCur.size :: muCur.extract 24 muCur.size ::
                 encodeScriptNum (pack17 ep2) :: encodeScriptNum (pack17 blk1') :: afterRoll,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+((1+65)+(1+(1+((1+114)+(1+(1+((1+1123)+0))))))))))))) = 1316)
    apply rt_drop hact (by omega) h16
    apply rt_rot hact (by omega) h17
    apply rt_drop hact (by omega) h18
    apply rt_smallInt 8 hact (by omega) h19
    apply rt_pick hcfg hact (by omega) h20 (fitsNum_small 8 (by decide)) rfl
    -- Push k16 (either opSmallInt or direct 1)
    have hStepK16 : RunsTo 1
        { ops := m2v2FnOps_88, ip := ip0 + 21, codeSep := cs,
          stack := encodeScriptNum (pack17 ep) :: encodeScriptNum shB.1 :: encodeScriptNum shB.2 :: rNext :: r0Bytes ::
                   encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
                   encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_88, ip := ip0 + 22, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k16) ::
                   encodeScriptNum (pack17 ep) :: encodeScriptNum shB.1 :: encodeScriptNum shB.2 :: rNext :: r0Bytes ::
                   encodeScriptNum (pack17 blk3) :: m2v2Pack51Asc qVecWs :: sCur :: muCur ::
                   encodeScriptNum (pack17 ep) :: encodeScriptNum (pack17 blk1) :: afterRoll,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      by_cases hle : k16 ≤ 16
      · rw [ite_eq_left hle] at h21
        exact rt_cast_cost (rfl : 1 + 0 = 1) (rt_smallInt k16 hact (by omega) h21 (runsTo_refl _))
      · rw [ite_eq_right hle] at h21
        have ⟨heq, hmin, hsz⟩ := hk16Enc (by omega)
        rw [← heq]
        exact rt_cast_cost (rfl : 1 + 0 = 1) (rt_push (.direct 1) k16Enc hcfg hact (by omega) h21 hmin hsz (runsTo_refl _))
    apply runsTo_trans hStepK16
    apply rt_push (.direct 1) _ hcfg hact (by omega) h22 (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn16_PICK_MULE_CANON_ROLL9 hact (by omega) h23
      hlk16 decode_m2v2FnBody_16 ⟨hcfg, htbl, rfl, rfl, rfl, k16, ep, eta, shB.2,
        encodeScriptNum shB.1, rNext, r0Bytes, encodeScriptNum (pack17 blk3),
        m2v2Pack51Asc qVecWs, sCur, muCur, encodeScriptNum (pack17 ep),
        encodeScriptNum (pack17 blk1) :: afterRoll, by omega, hep, heta, hshBS128, hpick16, rfl, rfl⟩
    apply rt_smallInt sShift hact (by omega) h24
    apply rt_push (.direct 1) _ hcfg hact (by omega) h25 (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn32_W0_COMBINE_B4 hact (by omega) h26
      hlk32 decode_m2v2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, sShift, PNat, pack17 ep, shB.1, unpack17 shB.2, ep1, blk1,
        rNext, r0Bytes, encodeScriptNum (pack17 blk3), m2v2Pack51Asc qVecWs, sCur, muCur, afterRoll,
        by omega, pack17_packedBound ep hep,
        by have h2s : 2 ^ sShift ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs16
           have hlim : PNat * 2 ^ 16 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
           exact Nat.le_trans (Nat.mul_le_mul_left PNat h2s) hlim,
        m2v2_unpack17_canon _, sc_ef3_mul_canon _ _, hblk1, hshBV128, rfl, rfl⟩
    have hBlk1Eq : EF3.add (EF3.add blk1 (EF3.mul (unpack17 shB.2) (EF3.scale (unpack17 (pack17 ep)) (Int.ofNat (2 ^ sShift)))))
        (EF3.mul (unpack17 shB.1) ep1) = blk1' := by
      rw [sc_unpack17_pack17 hep, m2v2_ef3_add_assoc]; rfl
    rw [hBlk1Eq]
    apply rt_smallInt k24 hact (by omega) h27
    apply rt_push (.direct 1) _ hcfg hact (by omega) h28 (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn24_W0_DISPATCH_AC hact (by omega) h29
      hlk24 decode_m2v2FnBody_24 ⟨hcfg, htbl, rfl, rfl, rfl, k24, ep1, eta, blk3,
        encodeScriptNum (pack17 blk1'), rNext, r0Bytes, m2v2Pack51Asc qVecWs, sCur, muCur, afterRoll,
        by omega, sc_ef3_mul_canon _ _, heta, hblk3, hr0Sz, hr0C,
        by dsimp [rNext]; rw [ba_size_extract _ (24 * nRest) rRem.size (by omega)]; omega,
        by rw [m2v2Pack51Asc_size]; omega, by rw [m2v2Pack51Asc_size]; omega, hsCurSz, hmuCurSz,
        hmu0C, hs0C, hs1C,
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := qVecWs) (by omega) hqVecB,
        hpick24, rfl, rfl⟩
    have hqTail : (m2v2Pack51Asc qVecWs).extract 408 (m2v2Pack51Asc qVecWs).size = m2v2Pack51Asc (qVecWs.drop 8) :=
      m2v2Pack51Asc_extract_tail (ws := qVecWs) (k := 8) hqVecLen
    have hqChunk : ∀ i < 8, decodeScriptNum ((m2v2Pack51Asc qVecWs).extract (51 * i) (51 * (i + 1))) = (qVecWs.take 8).getD i 0 := fun i hi => by
      rw [m2v2Pack51Asc_chunk_decode (ws := qVecWs) (by omega) hqVecB]
      unfold List.getD; rw [List.getElem?_take_of_lt hi]
    dsimp only
    rw [hqTail, hqChunk 0 (by decide), hqChunk 1 (by decide), hqChunk 2 (by decide), hqChunk 3 (by decide),
        hqChunk 4 (by decide), hqChunk 5 (by decide), hqChunk 6 (by decide), hqChunk 7 (by decide),
        m2v2_ef3_add_assoc]
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 4: `fn88_phase3_L4` (`ip = 538..577`), `fn88_phase3_L5` (`ip = 577..628`), `fn88_phase4` (`ip = 628..668`) -/

set_option maxHeartbeats 800000 in
theorem fn88_phase3_L4
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (eq7Asc : List Int) (heqLen : eq7Asc.length = 128)
    (heqB : ∀ w ∈ eq7Asc, PackedBound (8 * PNat) w)
    (eta ep11 blk0 blk1 blk3 : EF3) (heta : eta.canonical) (hep11 : ep11.canonical)
    (_hblk0 : blk0.canonical) (_hblk1 : blk1.canonical) (hblk3 : blk3.canonical)
    (sAll rAll muAll betaPk : ByteArray) (rest alt : List ByteArray)
    (hsSz : sAll.size = 288) (hrSz : rAll.size = 1008) (hmuSz : muAll.size = 144)
    (hsCan : ∀ j < 12, (decodeEF3_24 (sAll.extract (24 * j) (24 * (j + 1)))).canonical)
    (hrCan : ∀ j < 42, (decodeEF3_24 (rAll.extract (24 * j) (24 * (j + 1)))).canonical)
    (hmuCan : ∀ j < 6, (decodeEF3_24 (muAll.extract (24 * j) (24 * (j + 1)))).canonical) :
    let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
    let r0 := decodeEF3_24 (rAll.extract 480 504)
    let rRest := m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9
    let ep12 := EF3.mul ep11 eta
    let ep13 := EF3.mul ep12 eta
    let blk2_4 := m2v2W0LayerShift ep11 ep12 9 r0 rRest ((eq7Asc.drop 0).take 55)
    let blk3_4 := EF3.add blk3 (m2v2W0QuadTerm r0 ep13 (decodeEF3_24 (muAll.extract 96 120))
                    (decodeEF3_24 (sAll.extract 192 216)) (decodeEF3_24 (sAll.extract 216 240))
                    ((eq7Asc.drop 32).take 8))
    RunsTo 5173
      { ops := m2v2FnOps_88, ip := 538, codeSep := cs,
        stack := rAll.extract 504 1008 :: rAll.extract 480 504 :: encodeScriptNum (pack17 blk3) :: sl 32 48 ::
                 sAll.extract 192 288 :: muAll.extract 96 144 :: encodeScriptNum (pack17 ep11) ::
                 encodeScriptNum (pack17 blk1) :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 0 55 :: betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 577, codeSep := cs,
        stack := rAll.extract 744 1008 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3_4) :: sl 40 48 ::
                 sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
                 encodeScriptNum (pack17 blk2_4) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk1 := w0p3_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_16
  have hlk22 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_22
  have hlk24 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_24
  have hlk39 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_39
  let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
  let w055 := (eq7Asc.drop 0).take 55
  let w3248 := (eq7Asc.drop 32).take 16
  have hw055Len : w055.length = 55 := by dsimp [w055]; simp [List.length_take, heqLen]
  have hw3248Len : w3248.length = 16 := by dsimp [w3248]; simp [List.length_take, List.length_drop, heqLen]
  have hw055B : ∀ w ∈ w055, PackedBound (8 * PNat) w := fun w hw => heqB w (List.mem_of_mem_take hw)
  have hw3248B : ∀ w ∈ w3248, PackedBound (8 * PNat) w := fun w hw => heqB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hrRemSz : (rAll.extract 504 1008).size = 504 := by rw [ba_size_extract _ 504 1008 (by decide)]; omega
  have hr0Sz : (rAll.extract 480 504).size = 24 := by rw [ba_size_extract _ 480 504 (by decide)]; omega
  have hr0C : (decodeEF3_24 (rAll.extract 480 504)).canonical := hrCan 20 (by decide)
  have hrRest0 : (rAll.extract 504 1008).extract 0 216 = rAll.extract 504 720 :=
    m2v2_ba_extract_shift rAll 504 504 0 216 (by omega) (by decide) (by decide)
  have hrRest1 : (rAll.extract 504 1008).extract 216 504 = rAll.extract 720 1008 :=
    m2v2_ba_extract_shift rAll 504 504 216 504 (by omega) (by decide) (by decide)
  have hrRestC : ∀ j < 9, (decodeEF3_24 ((rAll.extract 504 720).extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    have he := m2v2_ba_extract_shift rAll 504 216 (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)
    rw [show 504 + 24 * j = 24 * (21 + j) by omega, show 504 + 24 * (j + 1) = 24 * (21 + j + 1) by omega] at he
    rw [he]; exact hrCan (21 + j) (by omega)
  let r0 := decodeEF3_24 (rAll.extract 480 504)
  let c0 := w055.getD 0 0
  let shA := m2v2EvalShiftSpec r0 ((w055.drop 1).take 9) c0 (c0 + c0)
  have hshA_dec : m2v2EvalShiftSpec r0 (m2v2Decode51Slice ((sl 0 55).extract 51 510) 9)
      (decodeScriptNum ((sl 0 55).extract 0 51))
      (decodeScriptNum ((sl 0 55).extract 0 51) + decodeScriptNum ((sl 0 55).extract 0 51)) = shA := by
    rw [m2v2Pack51Asc_chunk_decode (ws := w055) (i := 0) (by omega) hw055B,
        m2v2Pack51Asc_decode51Slice_1_9 (ws := w055) (by omega) hw055B]
  have hPre : RunsTo 600
      { ops := m2v2FnOps_88, ip := 538, codeSep := cs,
        stack := rAll.extract 504 1008 :: rAll.extract 480 504 :: encodeScriptNum (pack17 blk3) :: sl 32 48 ::
                 sAll.extract 192 288 :: muAll.extract 96 144 :: encodeScriptNum (pack17 ep11) ::
                 encodeScriptNum (pack17 blk1) :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 0 55 :: betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 543, codeSep := cs,
        stack := rAll.extract 504 720 :: encodeScriptNum shA.1 :: encodeScriptNum shA.2 :: m2v2Pack51Asc (w055.drop 10) ::
                 rAll.extract 720 1008 :: rAll.extract 480 504 :: encodeScriptNum (pack17 blk3) :: sl 32 48 ::
                 sAll.extract 192 288 :: muAll.extract 96 144 :: encodeScriptNum (pack17 ep11) ::
                 encodeScriptNum (pack17 blk1) :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+595)+0)))) = 600)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 18 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_216]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 19 (by decide)) (fitsNum_small 216 (by decide)) (by omega)
    rw [hrRemSz, hrRest0, hrRest1]
    apply rt_smallInt 12 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 20 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn39_W0_SHIFT_BLOCK_BB hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 22 (by decide))
      hlk39 decode_m2v2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, 12,
        rAll.extract 720 1008, rAll.extract 504 720, rAll.extract 480 504, sl 0 55, _, _, by decide,
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen],
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen],
        hr0Sz, hr0C,
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := w055) (by omega) hw055B,
        rfl, rfl, rfl⟩
    rw [hshA_dec, m2v2Pack51Asc_extract_tail (ws := w055) (k := 10) (by omega)]
    exact runsTo_refl _
  have ⟨hshAV, hshAS⟩ := m2v2_shA_bounds (ws := w055) hr0C (by omega) hw055B
  have hLoop := fn88_shift_loop (ops := m2v2FnOps_88) (ip0 := 543) tx idx cfg hcfg fn htbl cs ctrl hact
    5 (by decide) (ByteArray.mk #[0xff, 0x00]) m2v2_w0_enc_255 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c13 23 (by decide)) (fn88_op_c13 24 (by decide)) (fn88_op_c13 25 (by decide))
    (fn88_op_c13 26 (by decide)) (fn88_op_c13 27 (by decide)) (fn88_op_c13 28 (by decide))
    (fn88_op_c13 29 (by decide)) (fn88_op_c13 30 (by decide)) (fn88_op_c13 31 (by decide))
    (fn88_op_c13 32 (by decide)) (fn88_op_c13 33 (by decide))
    9 (8 * PNat + 3 * PNat ^ 2) (16 * PNat + 9 * (8 * PNat)) (by decide) (by decide)
    (rAll.extract 504 720) (by rw [ba_size_extract _ 504 720 (by decide)]; omega) hrRestC
    (w055.drop 10) (by simp [List.length_drop, hw055Len]) (by simp [List.length_drop, hw055Len])
    (fun w hw => hw055B w (List.mem_of_mem_drop hw))
    shA.1 shA.2 hshAV (by unfold PNat; decide) hshAS (by unfold PNat; decide)
    (rAll.extract 720 1008 :: rAll.extract 480 504 :: encodeScriptNum (pack17 blk3) :: sl 32 48 ::
     sAll.extract 192 288 :: muAll.extract 96 144 :: encodeScriptNum (pack17 ep11) ::
     encodeScriptNum (pack17 blk1) :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: betaPk :: encodeScriptNum (pack17 eta) :: rest) alt
  let shB := m2v2ShiftLoopSpec 5 (m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9) (w055.drop 10) shA.1 shA.2
  have ⟨hshBV, hshBS⟩ := m2v2_shiftLoop5_bounds
    (rs := m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9) (ws := w055.drop 10)
    (by intro r hr; unfold m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; simpa using hrRestC j hj)
    (by unfold m2v2DecodeEF3Slice; simp [List.length_drop, hw055Len])
    (fun w hw => hw055B w (List.mem_of_mem_drop hw)) hshAV hshAS
  have hshLen : (m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9).length = 9 := by unfold m2v2DecodeEF3Slice; simp
  rw [hshLen] at hshBV hshBS
  have hshBV128 : PackedBound (128 * 256 ^ 16) shB.1 := packedBound_mono (by unfold PNat; decide) hshBV
  have hshBS128 : PackedBound (128 * 256 ^ 16) shB.2 := packedBound_mono (by unfold PNat; decide) hshBS
  let ep12 := EF3.mul ep11 eta
  let ep13 := EF3.mul ep12 eta
  let p1 := m2v2MulUnredPk (pack17 (unpack17 shB.2)) (pack17 (EF3.scale ep11 512))
  let p2 := m2v2MulUnredPk (pack17 (unpack17 shB.1)) (pack17 ep12)
  have ⟨hp1B, hp1U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_unpack17_canon shB.2))
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_ef3_scale_canon ep11 512))
  have ⟨hp2B, hp2U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_unpack17_canon shB.1))
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound ep12 (sc_ef3_mul_canon _ _))
  have h0B : PackedBound 1 (0 : Int) := ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩
  have h15le : 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h16le : 1 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h31le : 1 + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have huBlk2 : unpack17 (0 + p1 + p2) = m2v2W0LayerShift ep11 ep12 9 r0 (m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9) w055 := by
    rw [Int.zero_add, m2v2_unpack17_add hp1B hp2B (by unfold PNat; decide), hp1U, hp2U,
        sc_unpack17_pack17 (m2v2_unpack17_canon _), sc_unpack17_pack17 (m2v2_ef3_scale_canon _ _),
        sc_unpack17_pack17 (m2v2_unpack17_canon _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
    rfl
  let blk2_4 := m2v2W0LayerShift ep11 ep12 9 r0 (m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9) w055
  let blk3_4 := EF3.add blk3 (m2v2W0QuadTerm r0 ep13 (decodeEF3_24 (muAll.extract 96 120))
                  (decodeEF3_24 (sAll.extract 192 216)) (decodeEF3_24 (sAll.extract 216 240)) ((eq7Asc.drop 32).take 8))
  have hPost : RunsTo 1314
      { ops := m2v2FnOps_88, ip := 554, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum shB.1 :: encodeScriptNum shB.2 ::
                 m2v2Pack51Asc ((w055.drop 10).drop (5 * 9)) ::
                 rAll.extract 720 1008 :: rAll.extract 480 504 :: encodeScriptNum (pack17 blk3) :: sl 32 48 ::
                 sAll.extract 192 288 :: muAll.extract 96 144 :: encodeScriptNum (pack17 ep11) ::
                 encodeScriptNum (pack17 blk1) :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 577, codeSep := cs,
        stack := rAll.extract 744 1008 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3_4) :: sl 40 48 ::
                 sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
                 encodeScriptNum (pack17 blk2_4) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+((1+65)+(1+(1+((1+80)+(1+(1+(1+(1+(1+(1+(1+((1+23)+(1+(1+(1+((1+1123)+0)))))))))))))))))))))) = 1314)
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 34 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 35 (by decide))
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 36 (by decide))
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 37 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 38 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 15 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c13 39 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 0 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn16_PICK_MULE_CANON_ROLL9 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 1 (by decide))
      hlk16 decode_m2v2FnBody_16 ⟨hcfg, htbl, rfl, rfl, rfl, 15, ep11, eta, shB.2,
        encodeScriptNum shB.1, rAll.extract 720 1008, rAll.extract 480 504, encodeScriptNum (pack17 blk3),
        sl 32 48, sAll.extract 192 288, muAll.extract 96 144, encodeScriptNum (pack17 ep11),
        _, by decide, hep11, heta, hshBS128, rfl, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 2 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn22_LSHIFT_CANON_MULEU_PAIR hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 4 (by decide))
      hlk22 decode_m2v2FnBody_22 ⟨hcfg, htbl, rfl, rfl, rfl, 9, PNat, pack17 ep11, shB.1, unpack17 shB.2, ep12, _,
        by decide, pack17_packedBound ep11 hep11, by unfold PNat; decide, m2v2_unpack17_canon _, sc_ef3_mul_canon _ _, hshBV128, rfl, rfl⟩
    rw [sc_unpack17_pack17 hep11]
    apply rt_smallInt 10 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 5 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 6 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 7 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 8 (by decide))
      (packedBound_fitsNum (by decide) h0B) (packedBound_fitsNum h15le hp1B)
      (packedBound_fitsNum h16le (sc_packedBound_add h0B hp1B))
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 9 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 10 (by decide))
      (packedBound_fitsNum h16le (sc_packedBound_add h0B hp1B)) (packedBound_fitsNum h15le hp2B)
      (packedBound_fitsNum h31le (sc_packedBound_add (sc_packedBound_add h0B hp1B) hp2B))
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 11 (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 12 (by decide))
      hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, 0 + p1 + p2, _,
        packedBound_mono h31le (sc_packedBound_add (sc_packedBound_add h0B hp1B) hp2B), rfl, rfl⟩
    rw [huBlk2]
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 13 (by decide))
    apply rt_smallInt 12 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 14 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 15 (by decide)) (by decide) (by decide)
    have hr720Sz : (rAll.extract 720 1008).size = 288 := by rw [ba_size_extract _ 720 1008 (by decide)]; omega
    have hs192Sz : (sAll.extract 192 288).size = 96 := by rw [ba_size_extract _ 192 288 (by decide)]; omega
    have hmu96Sz : (muAll.extract 96 144).size = 48 := by rw [ba_size_extract _ 96 144 (by decide)]; omega
    have hmu96_0 : (muAll.extract 96 144).extract 0 24 = muAll.extract 96 120 := m2v2_ba_extract_shift muAll 96 48 0 24 (by omega) (by decide) (by decide)
    have hmu96_1 : (muAll.extract 96 144).extract 24 48 = muAll.extract 120 144 := m2v2_ba_extract_shift muAll 96 48 24 48 (by omega) (by decide) (by decide)
    have hs192_0 : (sAll.extract 192 288).extract 0 24 = sAll.extract 192 216 := m2v2_ba_extract_shift sAll 192 96 0 24 (by omega) (by decide) (by decide)
    have hs192_1 : (sAll.extract 192 288).extract 24 48 = sAll.extract 216 240 := m2v2_ba_extract_shift sAll 192 96 24 48 (by omega) (by decide) (by decide)
    have hs192_2 : (sAll.extract 192 288).extract 48 96 = sAll.extract 240 288 := m2v2_ba_extract_shift sAll 192 96 48 96 (by omega) (by decide) (by decide)
    have hr720_0 : (rAll.extract 720 1008).extract 0 24 = rAll.extract 720 744 := m2v2_ba_extract_shift rAll 720 288 0 24 (by omega) (by decide) (by decide)
    have hr720_1 : (rAll.extract 720 1008).extract 24 288 = rAll.extract 744 1008 := m2v2_ba_extract_shift rAll 720 288 24 288 (by omega) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn24_W0_DISPATCH_AC hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 16 (by decide))
      hlk24 decode_m2v2FnBody_24 ⟨hcfg, htbl, rfl, rfl, rfl, 12, ep12, eta, blk3,
        encodeScriptNum (pack17 blk2_4), rAll.extract 720 1008, rAll.extract 480 504,
        sl 32 48, sAll.extract 192 288, muAll.extract 96 144, _,
        by decide, sc_ef3_mul_canon _ _, heta, hblk3, hr0Sz, hr0C, by omega,
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen],
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen],
        by omega, by omega,
        by rw [hmu96_0]; exact hmuCan 4 (by decide),
        by rw [hs192_0]; exact hsCan 8 (by decide),
        by rw [hs192_1]; exact hsCan 9 (by decide),
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := w3248) (by omega) hw3248B,
        rfl, rfl, rfl⟩
    have hqTail : (sl 32 48).extract 408 (sl 32 48).size = sl 40 48 := by
      have h := m2v2Pack51Asc_extract_tail (ws := w3248) (k := 8) (by omega)
      have hd : w3248.drop 8 = (eq7Asc.drop 40).take 8 := by dsimp [w3248]; rw [List.drop_take, List.drop_drop]
      rw [hd] at h; exact h
    have hqChunk : ∀ i < 8, decodeScriptNum ((sl 32 48).extract (51 * i) (51 * (i + 1))) = ((eq7Asc.drop 32).take 8).getD i 0 := fun i hi => by
      rw [m2v2Pack51Asc_chunk_decode (ws := w3248) (by omega) hw3248B]
      dsimp [w3248]; unfold List.getD; rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hi]
    dsimp only
    rw [hr720Sz, hs192Sz, hmu96Sz, hr720_0, hr720_1, hs192_0, hs192_1, hs192_2, hmu96_0, hmu96_1, hqTail,
        hqChunk 0 (by decide), hqChunk 1 (by decide), hqChunk 2 (by decide), hqChunk 3 (by decide),
        hqChunk 4 (by decide), hqChunk 5 (by decide), hqChunk 6 (by decide), hqChunk 7 (by decide),
        m2v2_ef3_add_assoc]
    exact runsTo_refl _
  exact rt_cast_cost (rfl : 600 + (1 + 9 * (142 + 55 * (5 - 1))) + 1314 = 5173)
    (runsTo_trans (runsTo_trans hPre hLoop) hPost)

set_option maxHeartbeats 800000 in
theorem fn88_phase3_L5
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (eq7Asc : List Int) (heqLen : eq7Asc.length = 128)
    (heqB : ∀ w ∈ eq7Asc, PackedBound (8 * PNat) w)
    (eta betaLu ep13 blk0 blk1 blk2 blk3 : EF3)
    (heta : eta.canonical) (hbeta : betaLu.canonical) (hep13 : ep13.canonical)
    (_hblk0 : blk0.canonical) (_hblk1 : blk1.canonical) (hblk2 : blk2.canonical) (hblk3 : blk3.canonical)
    (sAll rAll muAll : ByteArray) (rest alt : List ByteArray)
    (hsSz : sAll.size = 288) (hrSz : rAll.size = 1008) (hmuSz : muAll.size = 144)
    (hsCan : ∀ j < 12, (decodeEF3_24 (sAll.extract (24 * j) (24 * (j + 1)))).canonical)
    (hrCan : ∀ j < 42, (decodeEF3_24 (rAll.extract (24 * j) (24 * (j + 1)))).canonical)
    (hmuCan : ∀ j < 6, (decodeEF3_24 (muAll.extract (24 * j) (24 * (j + 1)))).canonical) :
    let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
    let r0 := decodeEF3_24 (rAll.extract 720 744)
    let rRest := m2v2DecodeEF3Slice (rAll.extract 744 1008) 0 11
    let ep14 := EF3.mul ep13 eta
    let blk2_5 := EF3.add blk2 (m2v2W0LayerShift ep13 ep14 11 r0 rRest ((eq7Asc.drop 55).take 65))
    let blk3_5 := EF3.add blk3 (m2v2W0QuadTerm r0 (EF3.mul eta betaLu) (decodeEF3_24 (muAll.extract 120 144))
                    (decodeEF3_24 (sAll.extract 240 264)) (decodeEF3_24 (sAll.extract 264 288))
                    ((eq7Asc.drop 40).take 8))
    RunsTo 5930
      { ops := m2v2FnOps_88, ip := 577, codeSep := cs,
        stack := rAll.extract 744 1008 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3) :: sl 40 48 ::
                 sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
                 encodeScriptNum (pack17 blk2) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 628, codeSep := cs,
        stack := encodeScriptNum (pack17 blk3_5) ::
                 m2v2Pack51Asc (((eq7Asc.drop 40).take 8).drop 8) ::
                 (sAll.extract 240 288).extract 48 48 :: (muAll.extract 120 144).extract 24 24 ::
                 encodeScriptNum (pack17 (EF3.mul ep14 eta)) ::
                 encodeScriptNum (pack17 blk2_5) :: (rAll.extract 744 1008).extract 264 264 ::
                 encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk0 := m2v2_lk_0 htbl
  have hlk4 := w0p3_lk_n htbl 4 (by decide) (by decide) m2v2FnBody_50 m2v2FnLookup_50
  have hlk5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_5
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_16
  have hlk26 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_26
  have hlk32 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_32
  have hlk39 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_39
  have hlk42 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_42
  let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
  let w55 := (eq7Asc.drop 55).take 65
  let w40 := (eq7Asc.drop 40).take 8
  have hw55Len : w55.length = 65 := by dsimp [w55]; simp [List.length_take, List.length_drop, heqLen]
  have hw40Len : w40.length = 8 := by dsimp [w40]; simp [List.length_take, List.length_drop, heqLen]
  have hw55B : ∀ w ∈ w55, PackedBound (8 * PNat) w := fun w hw => heqB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hw40B : ∀ w ∈ w40, PackedBound (8 * PNat) w := fun w hw => heqB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hrRemSz : (rAll.extract 744 1008).size = 264 := by rw [ba_size_extract _ 744 1008 (by decide)]; omega
  have hr0Sz : (rAll.extract 720 744).size = 24 := by rw [ba_size_extract _ 720 744 (by decide)]; omega
  have hr0C : (decodeEF3_24 (rAll.extract 720 744)).canonical := hrCan 30 (by decide)
  have hrRest0 : (rAll.extract 744 1008).extract 0 264 = rAll.extract 744 1008 :=
    m2v2_ba_extract_shift rAll 744 264 0 264 (by omega) (by decide) (by decide)
  have hrRestC : ∀ j < 11, (decodeEF3_24 ((rAll.extract 744 1008).extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    have he := m2v2_ba_extract_shift rAll 744 264 (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)
    rw [show 744 + 24 * j = 24 * (31 + j) by omega, show 744 + 24 * (j + 1) = 24 * (31 + j + 1) by omega] at he
    rw [he]; exact hrCan (31 + j) (by omega)
  let r0 := decodeEF3_24 (rAll.extract 720 744)
  let c0 := w55.getD 0 0
  let shA := m2v2EvalShiftSpec r0 ((w55.drop 1).take 9) c0 (c0 + c0)
  have hshA_dec : m2v2EvalShiftSpec r0 (m2v2Decode51Slice ((sl 55 120).extract 51 510) 9)
      (decodeScriptNum ((sl 55 120).extract 0 51))
      (decodeScriptNum ((sl 55 120).extract 0 51) + decodeScriptNum ((sl 55 120).extract 0 51)) = shA := by
    rw [m2v2Pack51Asc_chunk_decode (ws := w55) (i := 0) (by omega) hw55B,
        m2v2Pack51Asc_decode51Slice_1_9 (ws := w55) (by omega) hw55B]
  have hPre : RunsTo 600
      { ops := m2v2FnOps_88, ip := 577, codeSep := cs,
        stack := rAll.extract 744 1008 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3) :: sl 40 48 ::
                 sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
                 encodeScriptNum (pack17 blk2) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 582, codeSep := cs,
        stack := rAll.extract 744 1008 :: encodeScriptNum shA.1 :: encodeScriptNum shA.2 :: m2v2Pack51Asc (w55.drop 10) ::
                 (rAll.extract 744 1008).extract 264 264 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3) :: sl 40 48 ::
                 sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
                 encodeScriptNum (pack17 blk2) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+595)+0)))) = 600)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 17 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_264]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 18 (by decide)) (fitsNum_small 264 (by decide)) (by omega)
    rw [hrRemSz, hrRest0]
    apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 19 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 20 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn39_W0_SHIFT_BLOCK_BB hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 21 (by decide))
      hlk39 decode_m2v2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, 11,
        (rAll.extract 744 1008).extract 264 264, rAll.extract 744 1008, rAll.extract 720 744, sl 55 120, _, _, by decide,
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen],
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen],
        hr0Sz, hr0C,
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := w55) (by omega) hw55B,
        rfl, rfl, rfl⟩
    rw [hshA_dec, m2v2Pack51Asc_extract_tail (ws := w55) (k := 10) (by omega)]
    exact runsTo_refl _
  have ⟨hshAV, hshAS⟩ := m2v2_shA_bounds (ws := w55) hr0C (by omega) hw55B
  have hLoop := fn88_shift_loop (ops := m2v2FnOps_88) (ip0 := 582) tx idx cfg hcfg fn htbl cs ctrl hact
    5 (by decide) (ByteArray.mk #[0xff, 0x00]) m2v2_w0_enc_255 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c14 22 (by decide)) (fn88_op_c14 23 (by decide)) (fn88_op_c14 24 (by decide))
    (fn88_op_c14 25 (by decide)) (fn88_op_c14 26 (by decide)) (fn88_op_c14 27 (by decide))
    (fn88_op_c14 28 (by decide)) (fn88_op_c14 29 (by decide)) (fn88_op_c14 30 (by decide))
    (fn88_op_c14 31 (by decide)) (fn88_op_c14 32 (by decide))
    11 (8 * PNat + 3 * PNat ^ 2) (16 * PNat + 9 * (8 * PNat)) (by decide) (by decide)
    (rAll.extract 744 1008) hrRemSz hrRestC (w55.drop 10)
    (by simp [List.length_drop, hw55Len]) (by simp [List.length_drop, hw55Len])
    (fun w hw => hw55B w (List.mem_of_mem_drop hw))
    shA.1 shA.2 hshAV (by unfold PNat; decide) hshAS (by unfold PNat; decide)
    ((rAll.extract 744 1008).extract 264 264 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3) :: sl 40 48 ::
     sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
     encodeScriptNum (pack17 blk2) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest) alt
  let shB := m2v2ShiftLoopSpec 5 (m2v2DecodeEF3Slice (rAll.extract 744 1008) 0 11) (w55.drop 10) shA.1 shA.2
  have ⟨hshBV, hshBS⟩ := m2v2_shiftLoop5_bounds
    (rs := m2v2DecodeEF3Slice (rAll.extract 744 1008) 0 11) (ws := w55.drop 10)
    (by intro r hr; unfold m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; simpa using hrRestC j hj)
    (by unfold m2v2DecodeEF3Slice; simp [List.length_drop, hw55Len])
    (fun w hw => hw55B w (List.mem_of_mem_drop hw)) hshAV hshAS
  have hshLen : (m2v2DecodeEF3Slice (rAll.extract 744 1008) 0 11).length = 11 := by unfold m2v2DecodeEF3Slice; simp
  rw [hshLen] at hshBV hshBS
  have hshBV128 : PackedBound (128 * 256 ^ 16) shB.1 := packedBound_mono (by unfold PNat; decide) hshBV
  have hshBS128 : PackedBound (128 * 256 ^ 16) shB.2 := packedBound_mono (by unfold PNat; decide) hshBS
  let ep14 := EF3.mul ep13 eta
  let blk2_5 := EF3.add blk2 (m2v2W0LayerShift ep13 ep14 11 r0 (m2v2DecodeEF3Slice (rAll.extract 744 1008) 0 11) w55)
  let q5 := EF3.mul r0 (EF3.oneMinus r0)
  let eb := EF3.mul eta betaLu
  let negP := EF3.sub EF3.zero (EF3.mul q5 eb)
  let gL := decodeEF3_24 (muAll.extract 120 144)
  let t0 := decodeEF3_24 (sAll.extract 240 264)
  let t1 := decodeEF3_24 (sAll.extract 264 288)
  let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
  let w1 := EF3.mul t0 (EF3.oneMinus t1)
  let w2 := EF3.mul (EF3.oneMinus t0) t1
  let w3 := EF3.mul t0 t1
  let cs8 := fun i => unpack17 (w40.getD i 0)
  let dotA := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs8 0) w0))
              (EF3.mul (cs8 1) w1)) (EF3.mul (cs8 2) w2)) (EF3.mul (cs8 3) w3)
  let dotBPk := 0 + pack17 (EF3.mul (cs8 4) w0) + pack17 (EF3.mul (cs8 5) w1) +
                pack17 (EF3.mul (cs8 6) w2) + pack17 (EF3.mul (cs8 7) w3)
  have h0B : PackedBound 1 (0 : Int) := ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩
  have hdBPkB : PackedBound (1 + PNat + PNat + PNat + PNat) dotBPk :=
    sc_packedBound_add (sc_packedBound_add (sc_packedBound_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
      (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))
  have h4Ple : 1 + PNat + PNat + PNat + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have huDotB : unpack17 dotBPk =
      EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs8 4) w0))
              (EF3.mul (cs8 5) w1)) (EF3.mul (cs8 6) w2)) (EF3.mul (cs8 7) w3) := by
    have h1 : 1 + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h2 : 1 + PNat + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h3 : 1 + PNat + PNat + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h4 : 1 + PNat + PNat + PNat + PNat ≤ 256 ^ 17 := by unfold PNat; decide
    rw [m2v2_unpack17_add (sc_packedBound_add (sc_packedBound_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h4,
        m2v2_unpack17_add (sc_packedBound_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h3,
        m2v2_unpack17_add (sc_packedBound_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _))) (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h2,
        m2v2_unpack17_add h0B (pack17_packedBound _ (sc_ef3_mul_canon _ _)) h1,
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _),
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
    have hu0 : unpack17 0 = EF3.zero := by unfold unpack17 EF3.zero; decide
    rw [hu0]
  have hs240Sz : (sAll.extract 240 288).size = 48 := by rw [ba_size_extract _ 240 288 (by decide)]; omega
  have hmu120Sz : (muAll.extract 120 144).size = 24 := by rw [ba_size_extract _ 120 144 (by decide)]; omega
  have hs240_0 : (sAll.extract 240 288).extract 0 24 = sAll.extract 240 264 := m2v2_ba_extract_shift sAll 240 48 0 24 (by omega) (by decide) (by decide)
  have hs240_1 : (sAll.extract 240 288).extract 24 48 = sAll.extract 264 288 := m2v2_ba_extract_shift sAll 240 48 24 48 (by omega) (by decide) (by decide)
  have hmu120_0 : (muAll.extract 120 144).extract 0 24 = muAll.extract 120 144 := m2v2_ba_extract_shift muAll 120 24 0 24 (by omega) (by decide) (by decide)
  have hPost : RunsTo 1347
      { ops := m2v2FnOps_88, ip := 593, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum shB.1 :: encodeScriptNum shB.2 ::
                 m2v2Pack51Asc ((w55.drop 10).drop (5 * 11)) ::
                 (rAll.extract 744 1008).extract 264 264 :: rAll.extract 720 744 :: encodeScriptNum (pack17 blk3) :: sl 40 48 ::
                 sAll.extract 240 288 :: muAll.extract 120 144 :: encodeScriptNum (pack17 ep13) ::
                 encodeScriptNum (pack17 blk2) :: encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 628, codeSep := cs,
        stack := encodeScriptNum (pack17 (EF3.add blk3 (m2v2W0QuadTerm r0 eb gL t0 t1 w40))) ::
                 m2v2Pack51Asc (w40.drop 8) ::
                 (sAll.extract 240 288).extract 48 48 :: (muAll.extract 120 144).extract 24 24 ::
                 encodeScriptNum (pack17 (EF3.mul ep14 eta)) ::
                 encodeScriptNum (pack17 blk2_5) :: (rAll.extract 744 1008).extract 264 264 ::
                 encodeScriptNum (pack17 blk1) :: encodeScriptNum (pack17 blk0) ::
                 encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+((1+65)+(1+(1+((1+114)+(1+(1+(1+((1+34)+(1+(1+(1+((1+30)+(1+(1+((1+31)+(1+((1+34)+(1+(1+(1+(1+(1+((1+34)+(1+(1+((1+889)+(1+((1+81)+0)))))))))))))))))))))))))))))))))) = 1347)
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 33 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 34 (by decide))
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 35 (by decide))
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 36 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 37 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 14 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 38 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c14 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn16_PICK_MULE_CANON_ROLL9 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 0 (by decide))
      hlk16 decode_m2v2FnBody_16 ⟨hcfg, htbl, rfl, rfl, rfl, 14, ep13, eta, shB.2,
        encodeScriptNum shB.1, (rAll.extract 744 1008).extract 264 264, rAll.extract 720 744, encodeScriptNum (pack17 blk3),
        sl 40 48, sAll.extract 240 288, muAll.extract 120 144, encodeScriptNum (pack17 ep13),
        _, by decide, hep13, heta, hshBS128, rfl, rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 1 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn32_W0_COMBINE_B4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 3 (by decide))
      hlk32 decode_m2v2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, 11, PNat, pack17 ep13, shB.1, unpack17 shB.2, ep14, blk2,
        (rAll.extract 744 1008).extract 264 264, rAll.extract 720 744, encodeScriptNum (pack17 blk3),
        sl 40 48, sAll.extract 240 288, muAll.extract 120 144, _,
        by decide, pack17_packedBound ep13 hep13, by unfold PNat; decide, m2v2_unpack17_canon _, sc_ef3_mul_canon _ _, hblk2, hshBV128, rfl, rfl⟩
    rw [sc_unpack17_pack17 hep13, m2v2_ef3_add_assoc]
    apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 4 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 5 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 7 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, ep14, eta, _, sc_ef3_mul_canon _ _, heta, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 8 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 9 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 10 (by decide))
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 11 (by decide))
      hlk4 decode_m2v2FnBody_50 ⟨hcfg, rfl, rfl, rfl, rAll.extract 720 744, _, hr0Sz, hr0C, rfl, rfl⟩
    apply rt_dup hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 12 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 14 (by decide))
      hlk5 decode_m2v2FnBody_5 ⟨hcfg, htbl, rfl, rfl, rfl, r0, _, hr0C, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 15 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 16 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, r0, EF3.oneMinus r0, _, hr0C, m2v2_ef3_oneMinus_canon _, rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 17 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 18 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 19 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 20 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 22 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, eta, betaLu, _, heta, hbeta, rfl, rfl⟩
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 23 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 24 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn42_W0_BLOCK_BE hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 25 (by decide))
      hlk42 decode_m2v2FnBody_42 ⟨hcfg, htbl, rfl, rfl, rfl, q5, eb, blk3,
        encodeScriptNum (pack17 (EF3.mul ep14 eta)), encodeScriptNum (pack17 blk2_5),
        (rAll.extract 744 1008).extract 264 264, sl 40 48, sAll.extract 240 288, muAll.extract 120 144, _,
        sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, hblk3,
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen],
        by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen],
        by omega, by omega,
        by rw [hmu120_0]; exact hmuCan 5 (by decide),
        by rw [hs240_0]; exact hsCan 10 (by decide),
        by rw [hs240_1]; exact hsCan 11 (by decide),
        fun i hi => m2v2Pack51Asc_chunk_pb (ws := w40) (by omega) hw40B,
        rfl, rfl⟩
    rw [hs240Sz, hmu120Sz, hs240_0, hs240_1, hmu120_0, m2v2Pack51Asc_extract_tail (ws := w40) (k := 8) (by omega),
        m2v2_ef3_mul_comm eb q5]
    have hcEq : ∀ i < 8, decodeScriptNum ((sl 40 48).extract (51 * i) (51 * (i + 1))) = w40.getD i 0 :=
      fun i hi => m2v2Pack51Asc_chunk_decode (ws := w40) (by omega) hw40B
    dsimp only
    rw [hcEq 0 (by decide), hcEq 1 (by decide), hcEq 2 (by decide), hcEq 3 (by decide),
        hcEq 4 (by decide), hcEq 5 (by decide), hcEq 6 (by decide), hcEq 7 (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn26_W0_FIN_AE hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 27 (by decide))
      hlk26 decode_m2v2FnBody_26 ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add blk3 (EF3.mul dotA negP), EF3.mul negP gL, dotBPk,
        m2v2Pack51Asc (w40.drop 8), encodeScriptNum (pack17 w0), encodeScriptNum (pack17 w1),
        encodeScriptNum (pack17 w2), encodeScriptNum (pack17 w3),
        (sAll.extract 240 288).extract 48 48, (muAll.extract 120 144).extract 24 24,
        encodeScriptNum (pack17 negP), _,
        sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, packedBound_mono h4Ple hdBPkB, rfl, rfl⟩
    rw [huDotB, m2v2_ef3_add_assoc]
    exact runsTo_refl _
  exact rt_cast_cost (rfl : 600 + (1 + 11 * (142 + 55 * (5 - 1))) + 1347 = 5930)
    (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-- Phase 4 (`ip = 628..668`, exact cost `152`): combines `blk0..blk3` against `w0..w3`,
    multiplies by `pref`, packs via `PACK_EF_PK17` (`fn51`), and drops 7 temporaries. -/
theorem fn88_phase4
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (blk0 blk1 blk2 blk3 w0 w1 w2 w3 pref : EF3)
    (hblk0 : blk0.canonical) (hblk1 : blk1.canonical) (hblk2 : blk2.canonical) (hblk3 : blk3.canonical)
    (hw0 : w0.canonical) (hw1 : w1.canonical) (hw2 : w2.canonical) (hw3 : w3.canonical) (hpref : pref.canonical)
    (j1 j2 j3 j4 j6 j9 j10 : ByteArray) (rest alt : List ByteArray) :
    let comb := EF3.add (EF3.add (EF3.add (EF3.mul blk3 w3) (EF3.mul blk2 w2)) (EF3.mul blk1 w1)) (EF3.mul blk0 w0)
    RunsTo 162
      { ops := m2v2FnOps_88, ip := 628, codeSep := cs,
        stack := encodeScriptNum (pack17 blk3) :: j1 :: j2 :: j3 :: j4 ::
                 encodeScriptNum (pack17 blk2) :: j6 :: encodeScriptNum (pack17 blk1) ::
                 encodeScriptNum (pack17 blk0) :: j9 :: j10 :: rest,
        altStack := encodeScriptNum (pack17 w3) :: encodeScriptNum (pack17 w2) ::
                    encodeScriptNum (pack17 w1) :: encodeScriptNum (pack17 w0) ::
                    encodeScriptNum (pack17 pref) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 668, codeSep := cs,
        stack := encodeEF3_24 (EF3.mul comb pref) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := w0p3_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk3 := w0p3_lk_n htbl 3 (by decide) (by decide) m2v2FnBody_49 m2v2FnLookup_49
  have hlk5 := w0p3_lk_n htbl 5 (by decide) (by decide) m2v2FnBody_51 m2v2FnLookup_51
  let p3 := m2v2MulUnredPk (pack17 blk3) (pack17 w3)
  let p2 := m2v2MulUnredPk (pack17 blk2) (pack17 w2)
  let p1 := m2v2MulUnredPk (pack17 blk1) (pack17 w1)
  let p0 := m2v2MulUnredPk (pack17 blk0) (pack17 w0)
  have ⟨hp3B, hp3U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound blk3 hblk3) ((Nat.one_mul PNat).symm ▸ pack17_packedBound w3 hw3)
  have ⟨hp2B, hp2U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound blk2 hblk2) ((Nat.one_mul PNat).symm ▸ pack17_packedBound w2 hw2)
  have ⟨hp1B, hp1U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound blk1 hblk1) ((Nat.one_mul PNat).symm ▸ pack17_packedBound w1 hw1)
  have ⟨hp0B, hp0U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound blk0 hblk0) ((Nat.one_mul PNat).symm ▸ pack17_packedBound w0 hw0)
  have h15le : 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h30le : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h45le : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h60le : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have huComb : unpack17 (p3 + p2 + p1 + p0) =
      EF3.add (EF3.add (EF3.add (EF3.mul blk3 w3) (EF3.mul blk2 w2)) (EF3.mul blk1 w1)) (EF3.mul blk0 w0) := by
    rw [m2v2_unpack17_add (sc_packedBound_add (sc_packedBound_add hp3B hp2B) hp1B) hp0B (Nat.le_trans h60le h128lt),
        m2v2_unpack17_add (sc_packedBound_add hp3B hp2B) hp1B (Nat.le_trans h45le h128lt),
        m2v2_unpack17_add hp3B hp2B (Nat.le_trans h30le h128lt),
        hp3U, hp2U, hp1U, hp0U,
        sc_unpack17_pack17 hblk3, sc_unpack17_pack17 hw3, sc_unpack17_pack17 hblk2, sc_unpack17_pack17 hw2,
        sc_unpack17_pack17 hblk1, sc_unpack17_pack17 hw1, sc_unpack17_pack17 hblk0, sc_unpack17_pack17 hw0]
  apply rt_cast_cost (rfl : 1+(1+((1+11)+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+((1+23)+(1+(1+((1+34)+(1+((1+21)+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 162)
  apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 28 (by decide))
  apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 29 (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 30 (by decide))
    hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 blk3, pack17 w3, _, by decide, by decide, by decide,
      (Nat.one_mul PNat).symm ▸ pack17_packedBound blk3 hblk3, (Nat.one_mul PNat).symm ▸ pack17_packedBound w3 hw3, rfl, rfl⟩
  apply rt_smallInt 5 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 31 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 32 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 33 (by decide))
  apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 34 (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 35 (by decide))
    hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 blk2, pack17 w2, _, by decide, by decide, by decide,
      (Nat.one_mul PNat).symm ▸ pack17_packedBound blk2 hblk2, (Nat.one_mul PNat).symm ▸ pack17_packedBound w2 hw2, rfl, rfl⟩
  apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 36 (by decide))
  apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 37 (by decide))
  apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 38 (by decide))
    (packedBound_fitsNum h15le hp3B) (packedBound_fitsNum h15le hp2B) (packedBound_fitsNum h30le (sc_packedBound_add hp3B hp2B))
  apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c15 39 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 0 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 1 (by decide))
  apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 2 (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 3 (by decide))
    hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 blk1, pack17 w1, _, by decide, by decide, by decide,
      (Nat.one_mul PNat).symm ▸ pack17_packedBound blk1 hblk1, (Nat.one_mul PNat).symm ▸ pack17_packedBound w1 hw1, rfl, rfl⟩
  apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 4 (by decide))
  apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 5 (by decide))
  apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 6 (by decide))
    (packedBound_fitsNum h30le (sc_packedBound_add hp3B hp2B)) (packedBound_fitsNum h15le hp1B)
    (packedBound_fitsNum h45le (sc_packedBound_add (sc_packedBound_add hp3B hp2B) hp1B))
  apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 7 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 8 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 9 (by decide))
  apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 10 (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 11 (by decide))
    hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 blk0, pack17 w0, _, by decide, by decide, by decide,
      (Nat.one_mul PNat).symm ▸ pack17_packedBound blk0 hblk0, (Nat.one_mul PNat).symm ▸ pack17_packedBound w0 hw0, rfl, rfl⟩
  apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 12 (by decide))
  apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 13 (by decide))
  apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 14 (by decide))
    (packedBound_fitsNum h45le (sc_packedBound_add (sc_packedBound_add hp3B hp2B) hp1B)) (packedBound_fitsNum h15le hp0B)
    (packedBound_fitsNum h60le (sc_packedBound_add (sc_packedBound_add (sc_packedBound_add hp3B hp2B) hp1B) hp0B))
  apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 15 (by decide))
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 16 (by decide))
    hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, p3 + p2 + p1 + p0, _,
      packedBound_mono h60le (sc_packedBound_add (sc_packedBound_add (sc_packedBound_add hp3B hp2B) hp1B) hp0B), rfl, rfl⟩
  rw [huComb]
  apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 17 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 18 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 19 (by decide))
    hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl,
      EF3.add (EF3.add (EF3.add (EF3.mul blk3 w3) (EF3.mul blk2 w2)) (EF3.mul blk1 w1)) (EF3.mul blk0 w0),
      pref, _, sc_ef3_add_canon _ _, hpref, rfl, rfl⟩
  apply rt_smallInt 5 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 20 (by decide))
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 21 (by decide))
    hlk5 decode_m2v2FnBody_51 ⟨hcfg, rfl, rfl, rfl, _, _, sc_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_toAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 22 (by decide))
  apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 23 (by decide))
  apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 24 (by decide))
  apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 25 (by decide))
  apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 26 (by decide))
  apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c16 27 (by decide))
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
