import CashVM.WhirM2Blake3V2CertBlob2MainB

/-!
# CashVM.WhirM2Blake3V2CertBlob2MainC

Part C of the 100% separate-specification CashVM certification of `b2Fn71`
(`EVAL_AIR_AND_LEAF_V2`, 2,776 ops): covers `ip = 2034 .. 2776` (`eqGr`, all 8 LogUp
4-fraction groups consuming all 32 entries of `B2TTbl32`, `leafV` dot product,
`6 × DROP26`, and final output `[encodeEF3_24 leafV, encodeEF3_24 airV]`).

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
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

private theorem b2_fold_8 {n : Nat} {ops : Array Opcode} {ip cs : Nat}
    {a0 a1 a2 a3 a4 a5 a6 a7 x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat}
    {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

/-! ## Section 1: Semantic Value Definitions (`ip = 2034 .. 2776`) -/

def b2v_180 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 55))) (EF3.mul (b2v_14 c) (c.gc 0))
theorem b2v_180_canon (c : B2Ctx) : (b2v_180 c).canonical := sc_ef3_sub_canon _ _

def b2v_181 (c : B2Ctx) : EF3 := EF3.sub (b2v_160 c) (EF3.mul (b2v_14 c) (c.gc 1))
theorem b2v_181_canon (c : B2Ctx) : (b2v_181 c).canonical := sc_ef3_sub_canon _ _

def b2v_182 (c : B2Ctx) : EF3 := EF3.sub (b2v_160 c) (EF3.mul (b2v_14 c) (c.gc 2))
theorem b2v_182_canon (c : B2Ctx) : (b2v_182 c).canonical := sc_ef3_sub_canon _ _

def b2v_183 (c : B2Ctx) : EF3 := EF3.sub (b2v_160 c) (EF3.mul (b2v_14 c) (c.gc 3))
theorem b2v_183_canon (c : B2Ctx) : (b2v_183 c).canonical := sc_ef3_sub_canon _ _

def b2v_184 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 0 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 2))) (EF3.mul (b2v_110 c) (c.gc 7))) (EF3.mul (b2v_111 c) (c.gc 12))))
theorem b2v_184_canon (c : B2Ctx) : (b2v_184 c).canonical := sc_ef3_add_canon _ _

def b2v_185 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 1 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 0))) (EF3.mul (b2v_110 c) (c.gc 5))) (EF3.mul (b2v_111 c) (c.gc 10))))
theorem b2v_185_canon (c : B2Ctx) : (b2v_185 c).canonical := sc_ef3_add_canon _ _

def b2v_186 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 2 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 1))) (EF3.mul (b2v_110 c) (c.gc 6))) (EF3.mul (b2v_111 c) (c.gc 11))))
theorem b2v_186_canon (c : B2Ctx) : (b2v_186 c).canonical := sc_ef3_add_canon _ _

def b2v_187 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_180 c, b2v_181 c, b2v_182 c, b2v_183 c] [b2v_184 c, b2v_185 c, b2v_186 c, EF3.add ((b2TTblList c).getD 3 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 4))) (EF3.mul (b2v_110 c) (c.gc 9))) (EF3.mul (b2v_111 c) (c.gc 14))))]).1 (EF3.mul (m2v2Combine4Frac [b2v_180 c, b2v_181 c, b2v_182 c, b2v_183 c] [b2v_184 c, b2v_185 c, b2v_186 c, EF3.add ((b2TTblList c).getD 3 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 4))) (EF3.mul (b2v_110 c) (c.gc 9))) (EF3.mul (b2v_111 c) (c.gc 14))))]).2 (c.lam))
theorem b2v_187_canon (c : B2Ctx) : (b2v_187 c).canonical := sc_ef3_add_canon _ _

def b2v_188 (c : B2Ctx) : EF3 := EF3.add (EF3.zero) (EF3.mul (b2v_187 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero))
theorem b2v_188_canon (c : B2Ctx) : (b2v_188 c).canonical := sc_ef3_add_canon _ _

def b2v_189 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 56))) (EF3.mul (b2v_14 c) (c.gc 4))
theorem b2v_189_canon (c : B2Ctx) : (b2v_189 c).canonical := sc_ef3_sub_canon _ _

def b2v_190 (c : B2Ctx) : EF3 := EF3.sub (b2v_160 c) (EF3.mul (b2v_14 c) (c.gc 5))
theorem b2v_190_canon (c : B2Ctx) : (b2v_190 c).canonical := sc_ef3_sub_canon _ _

def b2v_191 (c : B2Ctx) : EF3 := EF3.sub (b2v_160 c) (EF3.mul (b2v_14 c) (c.gc 6))
theorem b2v_191_canon (c : B2Ctx) : (b2v_191 c).canonical := sc_ef3_sub_canon _ _

def b2v_192 (c : B2Ctx) : EF3 := EF3.sub (b2v_160 c) (EF3.mul (b2v_14 c) (c.gc 7))
theorem b2v_192_canon (c : B2Ctx) : (b2v_192 c).canonical := sc_ef3_sub_canon _ _

def b2v_193 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 4 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 3))) (EF3.mul (b2v_110 c) (c.gc 8))) (EF3.mul (b2v_111 c) (c.gc 13))))
theorem b2v_193_canon (c : B2Ctx) : (b2v_193 c).canonical := sc_ef3_add_canon _ _

def b2v_194 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 5 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 15))) (EF3.mul (b2v_110 c) (c.gc 20))) (EF3.mul (b2v_111 c) (c.gc 25))))
theorem b2v_194_canon (c : B2Ctx) : (b2v_194 c).canonical := sc_ef3_add_canon _ _

def b2v_195 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 6 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 16))) (EF3.mul (b2v_110 c) (c.gc 21))) (EF3.mul (b2v_111 c) (c.gc 26))))
theorem b2v_195_canon (c : B2Ctx) : (b2v_195 c).canonical := sc_ef3_add_canon _ _

def b2v_196 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_189 c, b2v_190 c, b2v_191 c, b2v_192 c] [b2v_193 c, b2v_194 c, b2v_195 c, EF3.add ((b2TTblList c).getD 7 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 19))) (EF3.mul (b2v_110 c) (c.gc 24))) (EF3.mul (b2v_111 c) (c.gc 29))))]).1 (EF3.mul (m2v2Combine4Frac [b2v_189 c, b2v_190 c, b2v_191 c, b2v_192 c] [b2v_193 c, b2v_194 c, b2v_195 c, EF3.add ((b2TTblList c).getD 7 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 19))) (EF3.mul (b2v_110 c) (c.gc 24))) (EF3.mul (b2v_111 c) (c.gc 29))))]).2 (c.lam))
theorem b2v_196_canon (c : B2Ctx) : (b2v_196 c).canonical := sc_ef3_add_canon _ _

def b2v_197 (c : B2Ctx) : EF3 := EF3.add (b2v_188 c) (EF3.mul (b2v_196 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero))
theorem b2v_197_canon (c : B2Ctx) : (b2v_197 c).canonical := sc_ef3_add_canon _ _

def b2v_198 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 57))) (EF3.mul (b2v_14 c) (c.gc 8))
theorem b2v_198_canon (c : B2Ctx) : (b2v_198 c).canonical := sc_ef3_sub_canon _ _

def b2v_199 (c : B2Ctx) : EF3 := EF3.sub (b2v_34 c) (EF3.mul (b2v_14 c) (c.gc 9))
theorem b2v_199_canon (c : B2Ctx) : (b2v_199 c).canonical := sc_ef3_sub_canon _ _

def b2v_200 (c : B2Ctx) : EF3 := EF3.sub (b2v_34 c) (EF3.mul (b2v_14 c) (c.gc 10))
theorem b2v_200_canon (c : B2Ctx) : (b2v_200 c).canonical := sc_ef3_sub_canon _ _

def b2v_201 (c : B2Ctx) : EF3 := EF3.sub (b2v_34 c) (EF3.mul (b2v_14 c) (c.gc 11))
theorem b2v_201_canon (c : B2Ctx) : (b2v_201 c).canonical := sc_ef3_sub_canon _ _

def b2v_202 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 8 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 17))) (EF3.mul (b2v_110 c) (c.gc 22))) (EF3.mul (b2v_111 c) (c.gc 27))))
theorem b2v_202_canon (c : B2Ctx) : (b2v_202 c).canonical := sc_ef3_add_canon _ _

def b2v_203 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 9 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 25))) (EF3.mul (b2v_110 c) (c.gc 48))) (EF3.mul (b2v_111 c) (c.gc 53))))
theorem b2v_203_canon (c : B2Ctx) : (b2v_203 c).canonical := sc_ef3_add_canon _ _

def b2v_204 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 10 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 26))) (EF3.mul (b2v_110 c) (c.gc 49))) (EF3.mul (b2v_111 c) (c.gc 54))))
theorem b2v_204_canon (c : B2Ctx) : (b2v_204 c).canonical := sc_ef3_add_canon _ _

def b2v_205 (c : B2Ctx) : EF3 := EF3.add (b2v_54 c) ⟨Int.ofNat 48, 0, 0⟩
theorem b2v_205_canon (c : B2Ctx) : (b2v_205 c).canonical := sc_ef3_add_canon _ _

def b2v_206 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_198 c, b2v_199 c, b2v_200 c, b2v_201 c] [b2v_202 c, b2v_203 c, b2v_204 c, EF3.add ((b2TTblList c).getD 11 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (b2v_54 c))) (EF3.mul (b2v_110 c) (⟨Int.ofNat 48, 0, 0⟩))) (EF3.mul (b2v_111 c) (b2v_205 c))))]).1 (EF3.mul (m2v2Combine4Frac [b2v_198 c, b2v_199 c, b2v_200 c, b2v_201 c] [b2v_202 c, b2v_203 c, b2v_204 c, EF3.add ((b2TTblList c).getD 11 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (b2v_54 c))) (EF3.mul (b2v_110 c) (⟨Int.ofNat 48, 0, 0⟩))) (EF3.mul (b2v_111 c) (b2v_205 c))))]).2 (c.lam))
theorem b2v_206_canon (c : B2Ctx) : (b2v_206 c).canonical := sc_ef3_add_canon _ _

def b2v_207 (c : B2Ctx) : EF3 := EF3.add (b2v_197 c) (EF3.mul (b2v_206 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero))
theorem b2v_207_canon (c : B2Ctx) : (b2v_207 c).canonical := sc_ef3_add_canon _ _

def b2v_208 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 58))) (EF3.mul (b2v_14 c) (c.gc 12))
theorem b2v_208_canon (c : B2Ctx) : (b2v_208 c).canonical := sc_ef3_sub_canon _ _

def b2v_209 (c : B2Ctx) : EF3 := EF3.sub (b2v_34 c) (EF3.mul (b2v_14 c) (c.gc 13))
theorem b2v_209_canon (c : B2Ctx) : (b2v_209 c).canonical := sc_ef3_sub_canon _ _

def b2v_210 (c : B2Ctx) : EF3 := EF3.sub (b2v_164 c) (EF3.mul (b2v_14 c) (c.gc 14))
theorem b2v_210_canon (c : B2Ctx) : (b2v_210 c).canonical := sc_ef3_sub_canon _ _

def b2v_211 (c : B2Ctx) : EF3 := EF3.sub (b2v_164 c) (EF3.mul (b2v_14 c) (c.gc 15))
theorem b2v_211_canon (c : B2Ctx) : (b2v_211 c).canonical := sc_ef3_sub_canon _ _

def b2v_212 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 12 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 18))) (EF3.mul (b2v_110 c) (c.gc 23))) (EF3.mul (b2v_111 c) (c.gc 28))))
theorem b2v_212_canon (c : B2Ctx) : (b2v_212 c).canonical := sc_ef3_add_canon _ _

def b2v_213 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 1, 0, 0⟩)) (EF3.mul (c.beta) (c.gc 63))) (EF3.mul (b2v_110 c) (EF3.zero))) (EF3.mul (b2v_111 c) (c.gc 63))
theorem b2v_213_canon (c : B2Ctx) : (b2v_213 c).canonical := sc_ef3_add_canon _ _

def b2v_214 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 13 EF3.zero) (EF3.mul (b2v_15 c) (b2v_213 c))
theorem b2v_214_canon (c : B2Ctx) : (b2v_214 c).canonical := sc_ef3_add_canon _ _

def b2v_215 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 32)) (b2v_177 c)
theorem b2v_215_canon (c : B2Ctx) : (b2v_215 c).canonical := sc_ef3_add_canon _ _

def b2v_216 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 37)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_137 c) EF3.one))
theorem b2v_216_canon (c : B2Ctx) : (b2v_216 c).canonical := sc_ef3_add_canon _ _

def b2v_217 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 14 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_173 c)) (EF3.mul (c.beta) (b2v_215 c))) (EF3.mul (b2v_110 c) (b2v_216 c))) (EF3.mul (b2v_111 c) (c.gc 42))))
theorem b2v_217_canon (c : B2Ctx) : (b2v_217 c).canonical := sc_ef3_add_canon _ _

def b2v_218 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 33)) (b2v_177 c)
theorem b2v_218_canon (c : B2Ctx) : (b2v_218 c).canonical := sc_ef3_add_canon _ _

def b2v_219 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 38)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_137 c) ⟨Int.ofNat 9, 0, 0⟩))
theorem b2v_219_canon (c : B2Ctx) : (b2v_219 c).canonical := sc_ef3_add_canon _ _

def b2v_220 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_208 c, b2v_209 c, b2v_210 c, b2v_211 c] [b2v_212 c, b2v_214 c, b2v_217 c, EF3.add ((b2TTblList c).getD 15 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_173 c)) (EF3.mul (c.beta) (b2v_218 c))) (EF3.mul (b2v_110 c) (b2v_219 c))) (EF3.mul (b2v_111 c) (c.gc 43))))]).1 (EF3.mul (m2v2Combine4Frac [b2v_208 c, b2v_209 c, b2v_210 c, b2v_211 c] [b2v_212 c, b2v_214 c, b2v_217 c, EF3.add ((b2TTblList c).getD 15 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_173 c)) (EF3.mul (c.beta) (b2v_218 c))) (EF3.mul (b2v_110 c) (b2v_219 c))) (EF3.mul (b2v_111 c) (c.gc 43))))]).2 (c.lam))
theorem b2v_220_canon (c : B2Ctx) : (b2v_220 c).canonical := sc_ef3_add_canon _ _

def b2v_221 (c : B2Ctx) : EF3 := EF3.add (b2v_207 c) (EF3.mul (b2v_220 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero))
theorem b2v_221_canon (c : B2Ctx) : (b2v_221 c).canonical := sc_ef3_add_canon _ _

def b2v_222 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (c.gc 59))) (EF3.mul (b2v_14 c) (c.gc 16))
theorem b2v_222_canon (c : B2Ctx) : (b2v_222 c).canonical := sc_ef3_sub_canon _ _

def b2v_223 (c : B2Ctx) : EF3 := EF3.sub (b2v_167 c) (EF3.mul (b2v_14 c) (c.gc 17))
theorem b2v_223_canon (c : B2Ctx) : (b2v_223 c).canonical := sc_ef3_sub_canon _ _

def b2v_224 (c : B2Ctx) : EF3 := EF3.sub (b2v_167 c) (EF3.mul (b2v_14 c) (c.gc 18))
theorem b2v_224_canon (c : B2Ctx) : (b2v_224 c).canonical := sc_ef3_sub_canon _ _

def b2v_225 (c : B2Ctx) : EF3 := EF3.sub (b2v_164 c) (EF3.mul (b2v_14 c) (c.gc 19))
theorem b2v_225_canon (c : B2Ctx) : (b2v_225 c).canonical := sc_ef3_sub_canon _ _

def b2v_226 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 16 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 30))) (EF3.mul (b2v_110 c) (c.gc 35))) (EF3.mul (b2v_111 c) (c.gc 40))))
theorem b2v_226_canon (c : B2Ctx) : (b2v_226 c).canonical := sc_ef3_add_canon _ _

def b2v_227 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 34)) ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)
theorem b2v_227_canon (c : B2Ctx) : (b2v_227 c).canonical := sc_ef3_add_canon _ _

def b2v_228 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 39)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_178 c) (b2v_137 c)))
theorem b2v_228_canon (c : B2Ctx) : (b2v_228 c).canonical := sc_ef3_add_canon _ _

def b2v_229 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_173 c)) (EF3.mul (c.beta) (b2v_227 c))) (EF3.mul (b2v_110 c) (b2v_228 c))) (EF3.mul (b2v_111 c) (c.gc 44))
theorem b2v_229_canon (c : B2Ctx) : (b2v_229 c).canonical := sc_ef3_add_canon _ _

def b2v_230 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 17 EF3.zero) (EF3.mul (b2v_15 c) (b2v_229 c))
theorem b2v_230_canon (c : B2Ctx) : (b2v_230 c).canonical := sc_ef3_add_canon _ _

def b2v_231 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 29)) ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)
theorem b2v_231_canon (c : B2Ctx) : (b2v_231 c).canonical := sc_ef3_add_canon _ _

def b2v_232 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (c.gc 47)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (EF3.add (b2v_178 c) (b2v_137 c)) EF3.one))
theorem b2v_232_canon (c : B2Ctx) : (b2v_232 c).canonical := sc_ef3_add_canon _ _

def b2v_233 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 18 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_173 c)) (EF3.mul (c.beta) (b2v_231 c))) (EF3.mul (b2v_110 c) (b2v_232 c))) (EF3.mul (b2v_111 c) (c.gc 52))))
theorem b2v_233_canon (c : B2Ctx) : (b2v_233 c).canonical := sc_ef3_add_canon _ _

def b2v_234 (c : B2Ctx) : EF3 := EF3.add (b2v_151 c) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2v_137 c))
theorem b2v_234_canon (c : B2Ctx) : (b2v_234 c).canonical := sc_ef3_add_canon _ _

def b2v_235 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_222 c, b2v_223 c, b2v_224 c, b2v_225 c] [b2v_226 c, b2v_230 c, b2v_233 c, EF3.add ((b2TTblList c).getD 19 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 4, 0, 0⟩)) (EF3.mul (c.beta) (b2v_176 c))) (EF3.mul (b2v_110 c) (b2v_234 c))) (EF3.mul (b2v_111 c) (c.gc 57))))]).1 (EF3.mul (m2v2Combine4Frac [b2v_222 c, b2v_223 c, b2v_224 c, b2v_225 c] [b2v_226 c, b2v_230 c, b2v_233 c, EF3.add ((b2TTblList c).getD 19 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 4, 0, 0⟩)) (EF3.mul (c.beta) (b2v_176 c))) (EF3.mul (b2v_110 c) (b2v_234 c))) (EF3.mul (b2v_111 c) (c.gc 57))))]).2 (c.lam))
theorem b2v_235_canon (c : B2Ctx) : (b2v_235 c).canonical := sc_ef3_add_canon _ _

def b2v_236 (c : B2Ctx) : EF3 := EF3.add (b2v_221 c) (EF3.mul (b2v_235 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero))
theorem b2v_236_canon (c : B2Ctx) : (b2v_236 c).canonical := sc_ef3_add_canon _ _

def b2v_237 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (c.gc 60))) (EF3.mul (b2v_14 c) (c.gc 20))
theorem b2v_237_canon (c : B2Ctx) : (b2v_237 c).canonical := sc_ef3_sub_canon _ _

def b2v_238 (c : B2Ctx) : EF3 := EF3.sub (b2v_164 c) (EF3.mul (b2v_14 c) (c.gc 21))
theorem b2v_238_canon (c : B2Ctx) : (b2v_238 c).canonical := sc_ef3_sub_canon _ _

def b2v_239 (c : B2Ctx) : EF3 := EF3.sub (b2v_161 c) (EF3.mul (b2v_14 c) (c.gc 22))
theorem b2v_239_canon (c : B2Ctx) : (b2v_239 c).canonical := sc_ef3_sub_canon _ _

def b2v_240 (c : B2Ctx) : EF3 := EF3.sub (b2v_161 c) (EF3.mul (b2v_14 c) (c.gc 23))
theorem b2v_240_canon (c : B2Ctx) : (b2v_240 c).canonical := sc_ef3_sub_canon _ _

def b2v_241 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 20 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 31))) (EF3.mul (b2v_110 c) (c.gc 36))) (EF3.mul (b2v_111 c) (c.gc 41))))
theorem b2v_241_canon (c : B2Ctx) : (b2v_241 c).canonical := sc_ef3_add_canon _ _

def b2v_242 (c : B2Ctx) : EF3 := EF3.add (b2v_159 c) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_137 c) ⟨Int.ofNat 8, 0, 0⟩))
theorem b2v_242_canon (c : B2Ctx) : (b2v_242 c).canonical := sc_ef3_add_canon _ _

def b2v_243 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 4, 0, 0⟩)) (EF3.mul (c.beta) (b2v_176 c))) (EF3.mul (b2v_110 c) (b2v_242 c))) (EF3.mul (b2v_111 c) (c.gc 58))
theorem b2v_243_canon (c : B2Ctx) : (b2v_243 c).canonical := sc_ef3_add_canon _ _

def b2v_244 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 21 EF3.zero) (EF3.mul (b2v_15 c) (b2v_243 c))
theorem b2v_244_canon (c : B2Ctx) : (b2v_244 c).canonical := sc_ef3_add_canon _ _

def b2v_245 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (b2v_140 c)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_137 c) ⟨Int.ofNat 8, 0, 0⟩))
theorem b2v_245_canon (c : B2Ctx) : (b2v_245 c).canonical := sc_ef3_add_canon _ _

def b2v_246 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 22 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_138 c))) (EF3.mul (b2v_111 c) (b2v_245 c))) (EF3.mul (b2v_112 c) (c.gc 55))))
theorem b2v_246_canon (c : B2Ctx) : (b2v_246 c).canonical := sc_ef3_add_canon _ _

def b2v_247 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (b2v_141 c)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_137 c) EF3.one))
theorem b2v_247_canon (c : B2Ctx) : (b2v_247 c).canonical := sc_ef3_add_canon _ _

def b2v_248 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_138 c))) (EF3.mul (b2v_111 c) (b2v_247 c))) (EF3.mul (b2v_112 c) (b2v_45 c))
theorem b2v_248_canon (c : B2Ctx) : (b2v_248 c).canonical := sc_ef3_add_canon _ _

def b2v_249 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_237 c, b2v_238 c, b2v_239 c, b2v_240 c] [b2v_241 c, b2v_244 c, b2v_246 c, EF3.add ((b2TTblList c).getD 23 EF3.zero) (EF3.mul (b2v_15 c) (b2v_248 c))]).1 (EF3.mul (m2v2Combine4Frac [b2v_237 c, b2v_238 c, b2v_239 c, b2v_240 c] [b2v_241 c, b2v_244 c, b2v_246 c, EF3.add ((b2TTblList c).getD 23 EF3.zero) (EF3.mul (b2v_15 c) (b2v_248 c))]).2 (c.lam))
theorem b2v_249_canon (c : B2Ctx) : (b2v_249 c).canonical := sc_ef3_add_canon _ _

def b2v_250 (c : B2Ctx) : EF3 := EF3.add (b2v_236 c) (EF3.mul (b2v_249 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero))
theorem b2v_250_canon (c : B2Ctx) : (b2v_250 c).canonical := sc_ef3_add_canon _ _

def b2v_251 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (c.gc 61))) (EF3.mul (b2v_14 c) (c.gc 24))
theorem b2v_251_canon (c : B2Ctx) : (b2v_251 c).canonical := sc_ef3_sub_canon _ _

def b2v_252 (c : B2Ctx) : EF3 := EF3.sub (b2v_161 c) (EF3.mul (b2v_14 c) (c.gc 25))
theorem b2v_252_canon (c : B2Ctx) : (b2v_252 c).canonical := sc_ef3_sub_canon _ _

def b2v_253 (c : B2Ctx) : EF3 := EF3.sub (b2v_161 c) (EF3.mul (b2v_14 c) (c.gc 26))
theorem b2v_253_canon (c : B2Ctx) : (b2v_253 c).canonical := sc_ef3_sub_canon _ _

def b2v_254 (c : B2Ctx) : EF3 := EF3.sub (b2v_171 c) (EF3.mul (b2v_14 c) (c.gc 27))
theorem b2v_254_canon (c : B2Ctx) : (b2v_254 c).canonical := sc_ef3_sub_canon _ _

def b2v_255 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 24 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 27))) (EF3.mul (b2v_110 c) (c.gc 45))) (EF3.mul (b2v_111 c) (c.gc 50))))
theorem b2v_255_canon (c : B2Ctx) : (b2v_255 c).canonical := sc_ef3_add_canon _ _

def b2v_256 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (b2v_142 c)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (EF3.add (b2v_137 c) ⟨Int.ofNat 9, 0, 0⟩))
theorem b2v_256_canon (c : B2Ctx) : (b2v_256 c).canonical := sc_ef3_add_canon _ _

def b2v_257 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_138 c))) (EF3.mul (b2v_111 c) (b2v_256 c))) (EF3.mul (b2v_112 c) (c.gc 56))
theorem b2v_257_canon (c : B2Ctx) : (b2v_257 c).canonical := sc_ef3_add_canon _ _

def b2v_258 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 25 EF3.zero) (EF3.mul (b2v_15 c) (b2v_257 c))
theorem b2v_258_canon (c : B2Ctx) : (b2v_258 c).canonical := sc_ef3_add_canon _ _

def b2v_259 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (b2v_143 c)) (EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2v_137 c))
theorem b2v_259_canon (c : B2Ctx) : (b2v_259 c).canonical := sc_ef3_add_canon _ _

def b2v_260 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 26 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_138 c))) (EF3.mul (b2v_111 c) (b2v_259 c))) (EF3.mul (b2v_112 c) (b2v_42 c))))
theorem b2v_260_canon (c : B2Ctx) : (b2v_260 c).canonical := sc_ef3_add_canon _ _

def b2v_261 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_28 c) (b2v_140 c)) (EF3.scale ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (Int.ofNat (2 ^ 4)))
theorem b2v_261_canon (c : B2Ctx) : (b2v_261 c).canonical := sc_ef3_add_canon _ _

def b2v_262 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_139 c))) (EF3.mul (b2v_111 c) (b2v_261 c))) (EF3.mul (b2v_112 c) (b2v_49 c))
theorem b2v_262_canon (c : B2Ctx) : (b2v_262 c).canonical := sc_ef3_add_canon _ _

def b2v_263 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_251 c, b2v_252 c, b2v_253 c, b2v_254 c] [b2v_255 c, b2v_258 c, b2v_260 c, EF3.add ((b2TTblList c).getD 27 EF3.zero) (EF3.mul (b2v_15 c) (b2v_262 c))]).1 (EF3.mul (m2v2Combine4Frac [b2v_251 c, b2v_252 c, b2v_253 c, b2v_254 c] [b2v_255 c, b2v_258 c, b2v_260 c, EF3.add ((b2TTblList c).getD 27 EF3.zero) (EF3.mul (b2v_15 c) (b2v_262 c))]).2 (c.lam))
theorem b2v_263_canon (c : B2Ctx) : (b2v_263 c).canonical := sc_ef3_add_canon _ _

def b2v_264 (c : B2Ctx) : EF3 := EF3.add (b2v_250 c) (EF3.mul (b2v_263 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero))
theorem b2v_264_canon (c : B2Ctx) : (b2v_264 c).canonical := sc_ef3_add_canon _ _

def b2v_265 (c : B2Ctx) : EF3 := EF3.sub (EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (b2v_179 c))) (EF3.mul (b2v_14 c) (c.gc 28))
theorem b2v_265_canon (c : B2Ctx) : (b2v_265 c).canonical := sc_ef3_sub_canon _ _

def b2v_266 (c : B2Ctx) : EF3 := EF3.sub (b2v_168 c) (EF3.mul (b2v_14 c) (c.gc 29))
theorem b2v_266_canon (c : B2Ctx) : (b2v_266 c).canonical := sc_ef3_sub_canon _ _

def b2v_267 (c : B2Ctx) : EF3 := EF3.sub (b2v_168 c) (EF3.mul (b2v_14 c) (c.gc 30))
theorem b2v_267_canon (c : B2Ctx) : (b2v_267 c).canonical := sc_ef3_sub_canon _ _

def b2v_268 (c : B2Ctx) : EF3 := EF3.sub (b2v_168 c) (EF3.mul (b2v_14 c) (c.gc 31))
theorem b2v_268_canon (c : B2Ctx) : (b2v_268 c).canonical := sc_ef3_sub_canon _ _

def b2v_269 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 28 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (b2v_172 c)) (EF3.mul (c.beta) (c.gc 28))) (EF3.mul (b2v_110 c) (c.gc 46))) (EF3.mul (b2v_111 c) (c.gc 51))))
theorem b2v_269_canon (c : B2Ctx) : (b2v_269 c).canonical := sc_ef3_add_canon _ _

def b2v_270 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_139 c))) (EF3.mul (b2v_111 c) (b2v_141 c))) (EF3.mul (b2v_112 c) (b2v_57 c))
theorem b2v_270_canon (c : B2Ctx) : (b2v_270 c).canonical := sc_ef3_add_canon _ _

def b2v_271 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 29 EF3.zero) (EF3.mul (b2v_15 c) (b2v_270 c))
theorem b2v_271_canon (c : B2Ctx) : (b2v_271 c).canonical := sc_ef3_add_canon _ _

def b2v_272 (c : B2Ctx) : EF3 := EF3.add ((b2TTblList c).getD 30 EF3.zero) (EF3.mul (b2v_15 c) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_139 c))) (EF3.mul (b2v_111 c) (b2v_142 c))) (EF3.mul (b2v_112 c) (b2v_50 c))))
theorem b2v_272_canon (c : B2Ctx) : (b2v_272 c).canonical := sc_ef3_add_canon _ _

def b2v_273 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gamma) (⟨Int.ofNat 3, 0, 0⟩)) (EF3.mul (c.beta) (b2v_136 c))) (EF3.mul (b2v_110 c) (b2v_139 c))) (EF3.mul (b2v_111 c) (b2v_143 c))) (EF3.mul (b2v_112 c) (b2v_56 c))
theorem b2v_273_canon (c : B2Ctx) : (b2v_273 c).canonical := sc_ef3_add_canon _ _

def b2v_274 (c : B2Ctx) : EF3 := EF3.add (m2v2Combine4Frac [b2v_265 c, b2v_266 c, b2v_267 c, b2v_268 c] [b2v_269 c, b2v_271 c, b2v_272 c, EF3.add ((b2TTblList c).getD 31 EF3.zero) (EF3.mul (b2v_15 c) (b2v_273 c))]).1 (EF3.mul (m2v2Combine4Frac [b2v_265 c, b2v_266 c, b2v_267 c, b2v_268 c] [b2v_269 c, b2v_271 c, b2v_272 c, EF3.add ((b2TTblList c).getD 31 EF3.zero) (EF3.mul (b2v_15 c) (b2v_273 c))]).2 (c.lam))
theorem b2v_274_canon (c : B2Ctx) : (b2v_274 c).canonical := sc_ef3_add_canon _ _

def b2v_275 (c : B2Ctx) : EF3 := EF3.add (b2v_264 c) (EF3.mul (b2v_274 c) ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero))
theorem b2v_275_canon (c : B2Ctx) : (b2v_275 c).canonical := sc_ef3_add_canon _ _


/-! ## Section 2: Phase Theorems (`ip = 2034 .. 2776`) -/

private theorem b2l_phaseC0_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 55))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide)))
private theorem b2l_phaseC0_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 55))) := sc_packedBound_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC0_hfmuM_0 c)
private theorem b2l_phaseC0_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 55))) = EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 55)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC0_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 55) (c.gc_canon 55 (by decide)))]
private theorem b2l_phaseC0_hfmuM_3 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 56))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide)))
private theorem b2l_phaseC0_hfmuA_4 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 56))) := sc_packedBound_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC0_hfmuM_3 c)
private theorem b2l_phaseC0_hfmuU_5 (c : B2Ctx) : unpack17 ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 56))) = EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 56)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC0_hfmuM_3 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 56) (c.gc_canon 56 (by decide)))]
private theorem b2Fn71_phaseC0_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 682
      { ops := m2v2B2FnOps_71, ip := 2034, codeSep := cs,
        stack := b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2052, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 147) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_67 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_67
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 598) + (1 + 0)))))))))))))))))) = 682 by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[140, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c50 34 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 140)) (b2_enc_u8_hi_n 140 140 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c50 35 (by decide))) (fitsNum_small 140 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c50 36 (by decide))) (by decide) (by decide)
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c50 37 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c50 38 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rGroupB, 0, _, (by rw [c.hRgr]; decide), fitsNum_small 0 (by decide), rfl, rfl⟩
  rw [b2_rgr_slice c 0 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[141, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c50 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 141)) (b2_enc_u8_hi_n 141 141 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 0 (by decide))) (fitsNum_small 141 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 1 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 2 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 3 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rGroupB, 24, _, (by rw [c.hRgr]; decide), fitsNum_small 24 (by decide), rfl, rfl⟩
  rw [b2_rgr_slice c 1 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[142, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 142)) (b2_enc_u8_hi_n 142 142 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 5 (by decide))) (fitsNum_small 142 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 7 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 8 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rGroupB, 48, _, (by rw [c.hRgr]; decide), fitsNum_small 48 (by decide), rfl, rfl⟩
  rw [b2_rgr_slice c 2 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 9 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn67_EQ3_TAB hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 10 (by decide))) hlk_b2_67 decode_m2v2B2FnBody_67 ⟨hcfg, htbl, rfl, rfl, rfl, c.grg 0, c.grg 1, c.grg 2, _, (c.grg_canon 0 (by decide)), (c.grg_canon 1 (by decide)), (c.grg_canon 2 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[147, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 147)) (b2_enc_u8_hi_n 147 147 rfl (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC0_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 132
      { ops := m2v2B2FnOps_71, ip := 2052, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 147) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2070, codeSep := cs,
        stack := ByteArray.mk #[10] :: encodeScriptNum (Int.ofNat 24) :: c.colLo :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_160 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  have hlk_b2_54 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_54
  apply rt_cast_cost (show (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + 0)))))))))))))))))) = 132 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[103]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 12 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn54_PICK_UNPACK24 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 13 (by decide))) hlk_b2_54 decode_m2v2B2FnBody_54 ⟨hcfg, htbl, rfl, rfl, rfl, 147, c.lamB, _, fitsNum_small 147 (by decide), rfl, c.hLam, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (c.lam))) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 14 (by decide))) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[23]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 23)) (b2_enc_u8_n 23 23 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 16 (by decide))) (fitsNum_small 23 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[22]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 17 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 22)) (b2_enc_u8_n 22 22 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 18 (by decide))) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 19 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 75)) (b2_enc_u8_n 75 75 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 20 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 21 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 75, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 55), pack17 (b2v_160 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 75 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_160 c) (b2v_160_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC0_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 22 (by decide))) (by decide) (by decide)
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 23 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 24 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 0, b2v_14 c, (pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 55)), _, (by rw [c.hColLo]; decide), fitsNum_small 0 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC0_hfmuA_1 c), by rw [b2_colLo_slice c 0 (by decide)]; exact (c.gc_canon 0 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC0_hfmuU_2 c), b2_colLo_slice c 0 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_180 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 26 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 27 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 24, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 24 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 29 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC0_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 274
      { ops := m2v2B2FnOps_71, ip := 2070, codeSep := cs,
        stack := ByteArray.mk #[10] :: encodeScriptNum (Int.ofNat 24) :: c.colLo :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_160 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2088, codeSep := cs,
        stack := ByteArray.mk #[79] :: encodeScriptNum (Int.ofNat 168) :: c.colLo :: encodeScriptNum (pack17 (c.gc 2)) :: encodeScriptNum (pack17 (b2v_172 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_183 c)) :: encodeScriptNum (pack17 (b2v_182 c)) :: encodeScriptNum (pack17 (b2v_181 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + ((1 + 26) + (1 + (1 + 0)))))))))))))))))) = 274 by decide)
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 30 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 24, b2v_14 c, pack17 (b2v_160 c), _, (by rw [c.hColLo]; decide), fitsNum_small 24 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_160 c) (b2v_160_canon c)), by rw [b2_colLo_slice c 1 (by decide)]; exact (c.gc_canon 1 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), b2_colLo_slice c 1 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_181 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 32 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 33 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 25, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 25 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 34 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 35 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 36 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 48, b2v_14 c, pack17 (b2v_160 c), _, (by rw [c.hColLo]; decide), fitsNum_small 48 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_160 c) (b2v_160_canon c)), by rw [b2_colLo_slice c 2 (by decide)]; exact (c.gc_canon 2 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), b2_colLo_slice c 2 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_182 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 38 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c51 39 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 26, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 26 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[72]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 0 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 72)) (b2_enc_u8_n 72 72 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 1 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 2 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 72, b2v_14 c, pack17 (b2v_160 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 72 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_160 c) (b2v_160_canon c)), by rw [b2_colLo_slice c 3 (by decide)]; exact (c.gc_canon 3 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), b2_colLo_slice c 3 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_183 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 4 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 5 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 48, _, (by rw [c.hColLo]; decide), fitsNum_small 48 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 2 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[168, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 168)) (b2_enc_u8_hi_n 168 168 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 7 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC0_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 456
      { ops := m2v2B2FnOps_71, ip := 2088, codeSep := cs,
        stack := ByteArray.mk #[79] :: encodeScriptNum (Int.ofNat 168) :: c.colLo :: encodeScriptNum (pack17 (c.gc 2)) :: encodeScriptNum (pack17 (b2v_172 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_183 c)) :: encodeScriptNum (pack17 (b2v_182 c)) :: encodeScriptNum (pack17 (b2v_181 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2106, codeSep := cs,
        stack := ByteArray.mk #[109] :: encodeScriptNum (Int.ofNat 144) :: c.colLo :: encodeScriptNum (pack17 (c.gc 1)) :: encodeScriptNum 1 :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_185 c)) :: encodeScriptNum (pack17 (b2v_184 c)) :: encodeScriptNum (pack17 (b2v_183 c)) :: encodeScriptNum (pack17 (b2v_182 c)) :: encodeScriptNum (pack17 (b2v_181 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 2 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_4 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_4
  have hlk_b2_11 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_11
  have hlk_b2_23 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_23
  have hlk_b2_32 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_32
  apply rt_cast_cost (show ((1 + 26) + (1 + (1 + ((1 + 165) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 28) + (1 + (1 + ((1 + 165) + (1 + (1 + ((1 + 28) + (1 + (1 + 0)))))))))))))))))) = 456 by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 8 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 168, _, (by rw [c.hColLo]; decide), fitsNum_small 168 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 7 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[32, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 288)) (b2_enc_u16_n 32 1 288 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[119]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 10 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 0 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn11_SLICE_ENC4_POP_1_9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 11 (by decide))) hlk_b2_11 decode_m2v2B2FnBody_11 ⟨hcfg, htbl, rfl, rfl, c.colLo, 288, b2v_172 c, c.gc 2, c.gc 7, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 0 EF3.zero, tt.hd 0, tt.tail 1, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), c.colLo, _, _, (by rw [c.hColLo]; decide), fitsNum_small 288 (by decide), (b2v_172_canon c), (c.gc_canon 2 (by decide)), (c.gc_canon 7 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 0 (by decide)), by rw [b2_colLo_slice c 12 (by decide)]; exact (c.gc_canon 12 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 12 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_184 c))) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 12 (by decide))) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 13 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 14 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 0, _, (by rw [c.hColLo]; decide), fitsNum_small 0 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 0 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[120]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 120)) (b2_enc_u8_n 120 120 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 16 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn4_SLICE_PICKA1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 17 (by decide))) hlk_b2_4 decode_m2v2B2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 120, _, (by rw [c.hColLo]; decide), fitsNum_small 120 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 5 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[115]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 19 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 1 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn23_SLICE_ENC4_POP_70_1_A0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 20 (by decide))) hlk_b2_23 decode_m2v2B2FnBody_23 ⟨hcfg, htbl, rfl, rfl, c.colLo, 240, ⟨Int.ofNat 1, 0, 0⟩, c.gc 0, c.gc 5, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 1 EF3.zero, tt.hd 1, tt.tail 2, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), c.colLo, _, _, (by rw [c.hColLo]; decide), fitsNum_small 240 (by decide), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 0 (by decide)), (c.gc_canon 5 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 1 (by decide)), by rw [b2_colLo_slice c 10 (by decide)]; exact (c.gc_canon 10 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 10 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_185 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 22 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn4_SLICE_PICKA1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 23 (by decide))) hlk_b2_4 decode_m2v2B2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 24, _, (by rw [c.hColLo]; decide), fitsNum_small 24 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 1 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[144, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 24 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 144)) (b2_enc_u8_hi_n 144 144 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 25 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC0_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 278
      { ops := m2v2B2FnOps_71, ip := 2106, codeSep := cs,
        stack := ByteArray.mk #[109] :: encodeScriptNum (Int.ofNat 144) :: c.colLo :: encodeScriptNum (pack17 (c.gc 1)) :: encodeScriptNum 1 :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_185 c)) :: encodeScriptNum (pack17 (b2v_184 c)) :: encodeScriptNum (pack17 (b2v_183 c)) :: encodeScriptNum (pack17 (b2v_182 c)) :: encodeScriptNum (pack17 (b2v_181 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 2 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2124, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 14)) :: encodeScriptNum (pack17 (c.gc 9)) :: encodeScriptNum (pack17 (c.gc 4)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_186 c)) :: encodeScriptNum (pack17 (b2v_185 c)) :: encodeScriptNum (pack17 (b2v_184 c)) :: encodeScriptNum (pack17 (b2v_183 c)) :: encodeScriptNum (pack17 (b2v_182 c)) :: encodeScriptNum (pack17 (b2v_181 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 3 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_7 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_7
  have hlk_b2_20 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_20
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  apply rt_cast_cost (show ((1 + 26) + (1 + (1 + ((1 + 162) + (1 + (1 + ((1 + 2) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + 0)))))))))))))))))) = 278 by decide)
  apply rt_invoke cert_m2v2_b2Fn7_SLICE_PICKA2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 26 (by decide))) hlk_b2_7 decode_m2v2B2FnBody_7 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 144, _, (by rw [c.hColLo]; decide), fitsNum_small 144 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 6 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[8, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 27 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 264)) (b2_enc_u16_n 8 1 264 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 28 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 2 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn20_SLICE_ENC4_POP_71 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 29 (by decide))) hlk_b2_20 decode_m2v2B2FnBody_20 ⟨hcfg, htbl, rfl, rfl, c.colLo, 264, ⟨Int.ofNat 1, 0, 0⟩, c.gc 1, c.gc 6, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 2 EF3.zero, tt.hd 2, tt.tail 3, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColLo]; decide), fitsNum_small 264 (by decide), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 1 (by decide)), (c.gc_canon 6 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 2 (by decide)), by rw [b2_colLo_slice c 11 (by decide)]; exact (c.gc_canon 11 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 11 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_186 c))) rfl
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 30 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 31 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 32 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colLo, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 96)) (b2_enc_u8_n 96 96 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 34 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn7_SLICE_PICKA2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 35 (by decide))) hlk_b2_7 decode_m2v2B2FnBody_7 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 96, _, (by rw [c.hColLo]; decide), fitsNum_small 96 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 4 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[216, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 216)) (b2_enc_u8_hi_n 216 216 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 37 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 38 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 216, _, (by rw [c.hColLo]; decide), fitsNum_small 216 (by decide), rfl, rfl⟩
  rw [b2_colLo_slice c 9 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[163, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c52 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 163)) (b2_enc_u8_hi_n 163 163 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 0 (by decide))) (fitsNum_small 163 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[80, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 1 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 336)) (b2_enc_u16_n 80 1 336 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 2 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 3 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 336, _, (by rw [c.hColLo]; decide), fitsNum_small 336 (by decide), rfl, rfl⟩
  rw [b2_colLo_slice c 14 (by decide)]
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC0_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 616
      { ops := m2v2B2FnOps_71, ip := 2124, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 14)) :: encodeScriptNum (pack17 (c.gc 9)) :: encodeScriptNum (pack17 (c.gc 4)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_186 c)) :: encodeScriptNum (pack17 (b2v_185 c)) :: encodeScriptNum (pack17 (b2v_184 c)) :: encodeScriptNum (pack17 (b2v_183 c)) :: encodeScriptNum (pack17 (b2v_182 c)) :: encodeScriptNum (pack17 (b2v_181 c)) :: encodeScriptNum (pack17 (b2v_180 c)) :: ByteArray.empty :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 3 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2135, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 4 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_3 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_3
  have hlk_b2_14 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_14
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + ((1 + 470) + (1 + (1 + ((1 + 48) + (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + 0))))))))))) = 616 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[97]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 4 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 3 (by decide)]
  apply b2_fold_4 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn3_ENC4_LOGUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 5 (by decide))) hlk_b2_3 decode_m2v2B2FnBody_3 ⟨hcfg, htbl, rfl, rfl, ⟨Int.ofNat 1, 0, 0⟩, c.gc 4, c.gc 9, c.gc 14, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 3 EF3.zero, b2v_180 c, b2v_181 c, b2v_182 c, b2v_183 c, b2v_184 c, b2v_185 c, b2v_186 c, c.lam, tt.hd 3, tt.tail 4, _, _, (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 4 (by decide)), (c.gc_canon 9 (by decide)), (c.gc_canon 14 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 3 (by decide)), (b2v_180_canon c), (b2v_181_canon c), (b2v_182_canon c), (b2v_183_canon c), (b2v_184_canon c), (b2v_185_canon c), (b2v_186_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_187 c))) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 6 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[118]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 7 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn14_PICK_FMA_PICK17_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 8 (by decide))) hlk_b2_14 decode_m2v2B2FnBody_14 ⟨hcfg, htbl, rfl, rfl, rfl, 3, 1, 1, 1, pack17 (b2v_187 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero), 0, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 3 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_187 c) (b2v_187_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 0 (by decide))), b2_pb_zero, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_unpack_zero, (unpack17_pack17 (b2v_187 c) (b2v_187_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 0 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_188 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 74)) (b2_enc_u8_n 74 74 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 10 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 11 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 74, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 56), pack17 (b2v_160 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 74 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_160 c) (b2v_160_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC0_hfmuA_4 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 12 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 96)) (b2_enc_u8_n 96 96 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 13 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 14 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 96, b2v_14 c, (pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 56)), _, (by rw [c.hColLo]; decide), fitsNum_small 96 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC0_hfmuA_4 c), by rw [b2_colLo_slice c 4 (by decide)]; exact (c.gc_canon 4 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC0_hfmuU_5 c), b2_colLo_slice c 4 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_189 c))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 2438
      { ops := m2v2B2FnOps_71, ip := 2034, codeSep := cs,
        stack := b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2135, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 4 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (682 + (132 + (274 + (456 + (278 + 616))))) = 2438 by decide)
  apply runsTo_trans (b2Fn71_phaseC0_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC0_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC0_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC0_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC0_c4 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC0_c5 c hcfg htbl hact tt rest alt)

private theorem b2l_phaseC1_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 57))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide)))
private theorem b2l_phaseC1_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 57))) := sc_packedBound_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC1_hfmuM_0 c)
private theorem b2l_phaseC1_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 57))) = EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 57)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC1_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 57) (c.gc_canon 57 (by decide)))]
private theorem b2Fn71_phaseC1_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 253
      { ops := m2v2B2FnOps_71, ip := 2135, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 4 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2153, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_172 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_192 c)) :: encodeScriptNum (pack17 (b2v_191 c)) :: encodeScriptNum (pack17 (b2v_190 c)) :: encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 4 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + 0)))))))))))))))))) = 253 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 16 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 17 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 24, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 24 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[120]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 120)) (b2_enc_u8_n 120 120 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 19 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 20 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 120, b2v_14 c, pack17 (b2v_160 c), _, (by rw [c.hColLo]; decide), fitsNum_small 120 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_160 c) (b2v_160_canon c)), by rw [b2_colLo_slice c 5 (by decide)]; exact (c.gc_canon 5 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), b2_colLo_slice c 5 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_190 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 22 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 23 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 25, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 25 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[144, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 24 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 144)) (b2_enc_u8_hi_n 144 144 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 25 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 26 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 144, b2v_14 c, pack17 (b2v_160 c), _, (by rw [c.hColLo]; decide), fitsNum_small 144 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_160 c) (b2v_160_canon c)), by rw [b2_colLo_slice c 6 (by decide)]; exact (c.gc_canon 6 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), b2_colLo_slice c 6 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_191 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 27 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 28 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 29 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 26, encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 26 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[168, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 168)) (b2_enc_u8_hi_n 168 168 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 31 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 32 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 168, b2v_14 c, pack17 (b2v_160 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 168 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_160 c) (b2v_160_canon c)), by rw [b2_colLo_slice c 7 (by decide)]; exact (c.gc_canon 7 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), b2_colLo_slice c 7 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_192 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 454
      { ops := m2v2B2FnOps_71, ip := 2153, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_172 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_192 c)) :: encodeScriptNum (pack17 (b2v_191 c)) :: encodeScriptNum (pack17 (b2v_190 c)) :: encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 4 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2171, codeSep := cs,
        stack := c.colLo :: encodeScriptNum 1 :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_194 c)) :: encodeScriptNum (pack17 (b2v_193 c)) :: encodeScriptNum (pack17 (b2v_192 c)) :: encodeScriptNum (pack17 (b2v_191 c)) :: encodeScriptNum (pack17 (b2v_190 c)) :: encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 6 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_4 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_4
  have hlk_b2_11 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_11
  have hlk_b2_23 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_23
  have hlk_b2_32 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_32
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  apply rt_cast_cost (show (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 165) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 28) + (1 + (1 + ((1 + 165) + 0)))))))))))))))))) = 454 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[72]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 72)) (b2_enc_u8_n 72 72 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 34 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 35 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 72, _, (by rw [c.hColLo]; decide), fitsNum_small 72 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 3 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[192, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 192)) (b2_enc_u8_hi_n 192 192 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 37 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 38 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 192, _, (by rw [c.hColLo]; decide), fitsNum_small 192 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 8 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[56, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c53 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 312)) (b2_enc_u16_n 56 1 312 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[119]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 0 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 4 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn11_SLICE_ENC4_POP_1_9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 1 (by decide))) hlk_b2_11 decode_m2v2B2FnBody_11 ⟨hcfg, htbl, rfl, rfl, c.colLo, 312, b2v_172 c, c.gc 3, c.gc 8, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 4 EF3.zero, tt.hd 4, tt.tail 5, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), c.colLo, _, _, (by rw [c.hColLo]; decide), fitsNum_small 312 (by decide), (b2v_172_canon c), (c.gc_canon 3 (by decide)), (c.gc_canon 8 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 4 (by decide)), by rw [b2_colLo_slice c 13 (by decide)]; exact (c.gc_canon 13 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 13 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_193 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[104, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 360)) (b2_enc_u16_n 104 1 360 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 3 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 4 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 360, _, (by rw [c.hColLo]; decide), fitsNum_small 360 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 15 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[224, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 480)) (b2_enc_u16_n 224 1 480 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 6 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn4_SLICE_PICKA1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 7 (by decide))) hlk_b2_4 decode_m2v2B2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 480, _, (by rw [c.hColLo]; decide), fitsNum_small 480 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 20 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[88, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 600)) (b2_enc_u16_n 88 2 600 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[115]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 9 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 5 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn23_SLICE_ENC4_POP_70_1_A0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 10 (by decide))) hlk_b2_23 decode_m2v2B2FnBody_23 ⟨hcfg, htbl, rfl, rfl, c.colLo, 600, ⟨Int.ofNat 1, 0, 0⟩, c.gc 15, c.gc 20, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 5 EF3.zero, tt.hd 5, tt.tail 6, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), c.colLo, _, _, (by rw [c.hColLo]; decide), fitsNum_small 600 (by decide), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 15 (by decide)), (c.gc_canon 20 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 5 (by decide)), by rw [b2_colLo_slice c 25 (by decide)]; exact (c.gc_canon 25 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 25 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_194 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 284
      { ops := m2v2B2FnOps_71, ip := 2171, codeSep := cs,
        stack := c.colLo :: encodeScriptNum 1 :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_194 c)) :: encodeScriptNum (pack17 (b2v_193 c)) :: encodeScriptNum (pack17 (b2v_192 c)) :: encodeScriptNum (pack17 (b2v_191 c)) :: encodeScriptNum (pack17 (b2v_190 c)) :: encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 6 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2189, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 24)) :: encodeScriptNum (pack17 (c.gc 19)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_195 c)) :: encodeScriptNum (pack17 (b2v_194 c)) :: encodeScriptNum (pack17 (b2v_193 c)) :: encodeScriptNum (pack17 (b2v_192 c)) :: encodeScriptNum (pack17 (b2v_191 c)) :: encodeScriptNum (pack17 (b2v_190 c)) :: encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 7 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_4 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_4
  have hlk_b2_7 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_7
  have hlk_b2_20 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_20
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  apply rt_cast_cost (show (1 + (1 + ((1 + 28) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 162) + (1 + (1 + ((1 + 2) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 22) + 0)))))))))))))))))) = 284 by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[128, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 384)) (b2_enc_u16_n 128 1 384 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 12 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn4_SLICE_PICKA1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 13 (by decide))) hlk_b2_4 decode_m2v2B2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 384, _, (by rw [c.hColLo]; decide), fitsNum_small 384 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 16 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[248, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 504)) (b2_enc_u16_n 248 1 504 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 15 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn7_SLICE_PICKA2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 16 (by decide))) hlk_b2_7 decode_m2v2B2FnBody_7 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 504, _, (by rw [c.hColLo]; decide), fitsNum_small 504 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 21 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[112, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 17 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 624)) (b2_enc_u16_n 112 2 624 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 18 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 6 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn20_SLICE_ENC4_POP_71 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 19 (by decide))) hlk_b2_20 decode_m2v2B2FnBody_20 ⟨hcfg, htbl, rfl, rfl, c.colLo, 624, ⟨Int.ofNat 1, 0, 0⟩, c.gc 16, c.gc 21, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 6 EF3.zero, tt.hd 6, tt.tail 7, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColLo]; decide), fitsNum_small 624 (by decide), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 16 (by decide)), (c.gc_canon 21 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 6 (by decide)), by rw [b2_colLo_slice c 26 (by decide)]; exact (c.gc_canon 26 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 26 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_195 c))) rfl
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 20 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 21 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 22 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colLo, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[200, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 456)) (b2_enc_u16_n 200 1 456 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 24 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn7_SLICE_PICKA2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 25 (by decide))) hlk_b2_7 decode_m2v2B2FnBody_7 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 456, _, (by rw [c.hColLo]; decide), fitsNum_small 456 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 19 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[64, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 576)) (b2_enc_u16_n 64 2 576 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 27 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 28 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 576, _, (by rw [c.hColLo]; decide), fitsNum_small 576 (by decide), rfl, rfl⟩
  rw [b2_colLo_slice c 24 (by decide)]
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 645
      { ops := m2v2B2FnOps_71, ip := 2189, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 24)) :: encodeScriptNum (pack17 (c.gc 19)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_195 c)) :: encodeScriptNum (pack17 (b2v_194 c)) :: encodeScriptNum (pack17 (b2v_193 c)) :: encodeScriptNum (pack17 (b2v_192 c)) :: encodeScriptNum (pack17 (b2v_191 c)) :: encodeScriptNum (pack17 (b2v_190 c)) :: encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 7 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2207, codeSep := cs,
        stack := ByteArray.mk #[76] :: encodeScriptNum (Int.ofNat 92) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 8 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_3 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_3
  have hlk_b2_14 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_14
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 470) + (1 + (1 + ((1 + 48) + (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + 0)))))))))))))))))) = 645 by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[163, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 29 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 163)) (b2_enc_u8_hi_n 163 163 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 30 (by decide))) (fitsNum_small 163 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[184, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 696)) (b2_enc_u16_n 184 2 696 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 32 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 33 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 696, _, (by rw [c.hColLo]; decide), fitsNum_small 696 (by decide), rfl, rfl⟩
  rw [b2_colLo_slice c 29 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[97]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 34 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 7 (by decide)]
  apply b2_fold_4 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn3_ENC4_LOGUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 35 (by decide))) hlk_b2_3 decode_m2v2B2FnBody_3 ⟨hcfg, htbl, rfl, rfl, ⟨Int.ofNat 1, 0, 0⟩, c.gc 19, c.gc 24, c.gc 29, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 7 EF3.zero, b2v_189 c, b2v_190 c, b2v_191 c, b2v_192 c, b2v_193 c, b2v_194 c, b2v_195 c, c.lam, tt.hd 7, tt.tail 8, _, _, (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 19 (by decide)), (c.gc_canon 24 (by decide)), (c.gc_canon 29 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 7 (by decide)), (b2v_189_canon c), (b2v_190_canon c), (b2v_191_canon c), (b2v_192_canon c), (b2v_193_canon c), (b2v_194_canon c), (b2v_195_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_196 c))) rfl
  apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 36 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[118]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 37 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn14_PICK_FMA_PICK17_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 38 (by decide))) hlk_b2_14 decode_m2v2B2FnBody_14 ⟨hcfg, htbl, rfl, rfl, rfl, 4, 1, 1, PNat, pack17 (b2v_196 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero), pack17 (b2v_188 c), encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 4 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_196 c) (b2v_196_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 1 (by decide))), (pack17_packedBound (b2v_188 c) (b2v_188_canon c)), rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_188 c) (b2v_188_canon c)), (unpack17_pack17 (b2v_196 c) (b2v_196_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 1 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_197 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c54 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 73)) (b2_enc_u8_n 73 73 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 0 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 1 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 73, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 57), pack17 (b2v_160 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 73 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_160 c) (b2v_160_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC1_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[192, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 192)) (b2_enc_u8_hi_n 192 192 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 3 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 4 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 192, b2v_14 c, (pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 57)), _, (by rw [c.hColLo]; decide), fitsNum_small 192 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC1_hfmuA_1 c), by rw [b2_colLo_slice c 8 (by decide)]; exact (c.gc_canon 8 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC1_hfmuU_2 c), b2_colLo_slice c 8 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_198 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[92]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 92)) (b2_enc_u8_n 92 92 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 6 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 253
      { ops := m2v2B2FnOps_71, ip := 2207, codeSep := cs,
        stack := ByteArray.mk #[76] :: encodeScriptNum (Int.ofNat 92) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 8 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2225, codeSep := cs,
        stack := ByteArray.mk #[68] :: encodeScriptNum (Int.ofNat 408) :: c.colLo :: encodeScriptNum (pack17 (b2v_172 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_201 c)) :: encodeScriptNum (pack17 (b2v_200 c)) :: encodeScriptNum (pack17 (b2v_199 c)) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 8 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + 0)))))))))))))))))) = 253 by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 7 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 92, encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 92 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[216, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 216)) (b2_enc_u8_hi_n 216 216 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 9 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 10 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 216, b2v_14 c, pack17 (b2v_34 c), _, (by rw [c.hColLo]; decide), fitsNum_small 216 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_34 c) (b2v_34_canon c)), by rw [b2_colLo_slice c 9 (by decide)]; exact (c.gc_canon 9 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), b2_colLo_slice c 9 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_199 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 93)) (b2_enc_u8_n 93 93 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 12 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 13 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 93, encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 93 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 15 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 16 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 240, b2v_14 c, pack17 (b2v_34 c), _, (by rw [c.hColLo]; decide), fitsNum_small 240 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_34 c) (b2v_34_canon c)), by rw [b2_colLo_slice c 10 (by decide)]; exact (c.gc_canon 10 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), b2_colLo_slice c 10 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_200 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[94]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 17 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 94)) (b2_enc_u8_n 94 94 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 18 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 19 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 94, encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 94 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[8, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 20 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 264)) (b2_enc_u16_n 8 1 264 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 21 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 22 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 264, b2v_14 c, pack17 (b2v_34 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 264 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_34 c) (b2v_34_canon c)), by rw [b2_colLo_slice c 11 (by decide)]; exact (c.gc_canon 11 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), b2_colLo_slice c 11 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_201 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[152, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 408)) (b2_enc_u16_n 152 1 408 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 24 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 452
      { ops := m2v2B2FnOps_71, ip := 2225, codeSep := cs,
        stack := ByteArray.mk #[68] :: encodeScriptNum (Int.ofNat 408) :: c.colLo :: encodeScriptNum (pack17 (b2v_172 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_201 c)) :: encodeScriptNum (pack17 (b2v_200 c)) :: encodeScriptNum (pack17 (b2v_199 c)) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 8 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2243, codeSep := cs,
        stack := ByteArray.mk #[79] :: encodeScriptNum (Int.ofNat 624) :: c.colLo :: encodeScriptNum 1 :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_203 c)) :: encodeScriptNum (pack17 (b2v_202 c)) :: encodeScriptNum (pack17 (b2v_201 c)) :: encodeScriptNum (pack17 (b2v_200 c)) :: encodeScriptNum (pack17 (b2v_199 c)) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 10 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_11 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_11
  have hlk_b2_23 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_23
  have hlk_b2_32 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_32
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  apply rt_cast_cost (show ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 165) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 165) + (1 + (1 + 0)))))))))))))))))) = 452 by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 25 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 408, _, (by rw [c.hColLo]; decide), fitsNum_small 408 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 17 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[16, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 528)) (b2_enc_u16_n 16 2 528 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 27 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 28 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 528, _, (by rw [c.hColLo]; decide), fitsNum_small 528 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 22 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[136, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 29 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 648)) (b2_enc_u16_n 136 2 648 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[119]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 30 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 8 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn11_SLICE_ENC4_POP_1_9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 31 (by decide))) hlk_b2_11 decode_m2v2B2FnBody_11 ⟨hcfg, htbl, rfl, rfl, c.colLo, 648, b2v_172 c, c.gc 17, c.gc 22, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 8 EF3.zero, tt.hd 8, tt.tail 9, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), c.colLo, _, _, (by rw [c.hColLo]; decide), fitsNum_small 648 (by decide), (b2v_172_canon c), (c.gc_canon 17 (by decide)), (c.gc_canon 22 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 8 (by decide)), by rw [b2_colLo_slice c 27 (by decide)]; exact (c.gc_canon 27 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 27 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_202 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[88, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 32 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 600)) (b2_enc_u16_n 88 2 600 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 33 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 34 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colHi, 600, _, (by rw [c.hColLo]; decide), fitsNum_small 600 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 25 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[128, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 384)) (b2_enc_u16_n 128 1 384 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 36 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 37 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 384, _, (by rw [c.hColHi]; decide), fitsNum_small 384 (by decide), rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 16 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[248, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 38 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 504)) (b2_enc_u16_n 248 1 504 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[115]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c55 39 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 9 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn23_SLICE_ENC4_POP_70_1_A0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 0 (by decide))) hlk_b2_23 decode_m2v2B2FnBody_23 ⟨hcfg, htbl, rfl, rfl, c.colHi, 504, ⟨Int.ofNat 1, 0, 0⟩, c.gc 25, c.gc 48, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 9 EF3.zero, tt.hd 9, tt.tail 10, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), c.colLo, _, _, (by rw [c.hColHi]; decide), fitsNum_small 504 (by decide), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 25 (by decide)), (c.gc_canon 48 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 9 (by decide)), by rw [b2_colHi_slice c 21 (by decide)]; exact (c.gc_canon 53 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 21 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_203 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[112, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 1 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 624)) (b2_enc_u16_n 112 2 624 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 2 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c6 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 257
      { ops := m2v2B2FnOps_71, ip := 2243, codeSep := cs,
        stack := ByteArray.mk #[79] :: encodeScriptNum (Int.ofNat 624) :: c.colLo :: encodeScriptNum 1 :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_203 c)) :: encodeScriptNum (pack17 (b2v_202 c)) :: encodeScriptNum (pack17 (b2v_201 c)) :: encodeScriptNum (pack17 (b2v_200 c)) :: encodeScriptNum (pack17 (b2v_199 c)) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 10 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2261, codeSep := cs,
        stack := ByteArray.mk #[97] :: encodeScriptNum (pack17 (b2v_205 c)) :: encodeScriptNum (Int.ofNat 48) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_204 c)) :: encodeScriptNum (pack17 (b2v_203 c)) :: encodeScriptNum (pack17 (b2v_202 c)) :: encodeScriptNum (pack17 (b2v_201 c)) :: encodeScriptNum (pack17 (b2v_200 c)) :: encodeScriptNum (pack17 (b2v_199 c)) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 11 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_01 := m2v2B2_lk_fn47 htbl
  have hlk_b2_4 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_4
  have hlk_b2_20 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_20
  have hlk_b2_32 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_32
  apply rt_cast_cost (show ((1 + 26) + (1 + (1 + ((1 + 28) + (1 + (1 + ((1 + 162) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 23) + (1 + 0)))))))))))))))))) = 257 by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 3 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colHi, 624, _, (by rw [c.hColLo]; decide), fitsNum_small 624 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 26 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[152, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 408)) (b2_enc_u16_n 152 1 408 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 5 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn4_SLICE_PICKA1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 6 (by decide))) hlk_b2_4 decode_m2v2B2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 408, _, (by rw [c.hColHi]; decide), fitsNum_small 408 (by decide), rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 17 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[16, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 7 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 528)) (b2_enc_u16_n 16 2 528 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 8 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 10 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn20_SLICE_ENC4_POP_71 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 9 (by decide))) hlk_b2_20 decode_m2v2B2FnBody_20 ⟨hcfg, htbl, rfl, rfl, c.colHi, 528, ⟨Int.ofNat 1, 0, 0⟩, c.gc 26, c.gc 49, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 10 EF3.zero, tt.hd 10, tt.tail 11, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 528 (by decide), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 26 (by decide)), (c.gc_canon 49 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 10 (by decide)), by rw [b2_colHi_slice c 22 (by decide)]; exact (c.gc_canon 54 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 22 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_204 c))) rfl
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 10 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 76)) (b2_enc_u8_n 76 76 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 12 (by decide))) (fitsNum_small 76 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 13 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 78)) (b2_enc_u8_n 78 78 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 15 (by decide))) (fitsNum_small 78 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  have haddk_3 := b2_packedBound_add_nat 48 (by unfold PNat; decide) (pack17_packedBound (b2v_54 c) (b2v_54_canon c))
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 17 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_54 c) (b2v_54_canon c))) (fitsNum_small 48 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) haddk_3.1)
  have huaddk_4 : unpack17 ((pack17 (b2v_54 c)) + Int.ofNat 48) = EF3.add (b2v_54 c) ⟨Int.ofNat 48, 0, 0⟩ := by rw [haddk_3.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_54 c) (b2v_54_canon c))]
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 18 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 19 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) haddk_3.1, rfl, rfl⟩
  rw [huaddk_4]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_205 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[97]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 20 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC1_c7 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 522
      { ops := m2v2B2FnOps_71, ip := 2261, codeSep := cs,
        stack := ByteArray.mk #[97] :: encodeScriptNum (pack17 (b2v_205 c)) :: encodeScriptNum (Int.ofNat 48) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_204 c)) :: encodeScriptNum (pack17 (b2v_203 c)) :: encodeScriptNum (pack17 (b2v_202 c)) :: encodeScriptNum (pack17 (b2v_201 c)) :: encodeScriptNum (pack17 (b2v_200 c)) :: encodeScriptNum (pack17 (b2v_199 c)) :: encodeScriptNum (pack17 (b2v_198 c)) :: encodeScriptNum (pack17 (b2v_197 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 11 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2265, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_160 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 12 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_3 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_3
  have hlk_b2_14 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_14
  apply rt_cast_cost (show ((1 + 470) + (1 + (1 + ((1 + 48) + 0)))) = 522 by decide)
  rw [tt.hSplit 11 (by decide)]
  apply b2_fold_2 (y := encodeScriptNum (pack17 ⟨Int.ofNat 48, 0, 0⟩)) (b2_enc_pack17_nat 48 (by unfold PNat; decide))
  apply b2_fold_4 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn3_ENC4_LOGUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 21 (by decide))) hlk_b2_3 decode_m2v2B2FnBody_3 ⟨hcfg, htbl, rfl, rfl, ⟨Int.ofNat 1, 0, 0⟩, b2v_54 c, ⟨Int.ofNat 48, 0, 0⟩, b2v_205 c, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 11 EF3.zero, b2v_198 c, b2v_199 c, b2v_200 c, b2v_201 c, b2v_202 c, b2v_203 c, b2v_204 c, c.lam, tt.hd 11, tt.tail 12, _, _, (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (b2v_54_canon c), (b2_ef3_nat_canon 48 (by unfold PNat; decide)), (b2v_205_canon c), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 11 (by decide)), (b2v_198_canon c), (b2v_199_canon c), (b2v_200_canon c), (b2v_201_canon c), (b2v_202_canon c), (b2v_203_canon c), (b2v_204_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_206 c))) rfl
  apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 22 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[118]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 23 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn14_PICK_FMA_PICK17_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 24 (by decide))) hlk_b2_14 decode_m2v2B2FnBody_14 ⟨hcfg, htbl, rfl, rfl, rfl, 5, 1, 1, PNat, pack17 (b2v_206 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero), pack17 (b2v_197 c), encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 5 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_206 c) (b2v_206_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 2 (by decide))), (pack17_packedBound (b2v_197 c) (b2v_197_canon c)), rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_197 c) (b2v_197_canon c)), (unpack17_pack17 (b2v_206 c) (b2v_206_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 2 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_207 c))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 3120
      { ops := m2v2B2FnOps_71, ip := 2135, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_189 c)) :: encodeScriptNum (pack17 (b2v_188 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 4 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2265, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_160 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 12 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (253 + (454 + (284 + (645 + (253 + (452 + (257 + 522))))))) = 3120 by decide)
  apply runsTo_trans (b2Fn71_phaseC1_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1_c4 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1_c5 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1_c6 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC1_c7 c hcfg htbl hact tt rest alt)

private theorem b2l_phaseC2_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 58))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide)))
private theorem b2l_phaseC2_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 58))) := sc_packedBound_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC2_hfmuM_0 c)
private theorem b2l_phaseC2_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 58))) = EF3.add (b2v_160 c) (EF3.mul (b2v_162 c) (c.gc 58)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_160 c) (b2v_160_canon c)) (b2l_phaseC2_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_160 c) (b2v_160_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 58) (c.gc_canon 58 (by decide)))]
private theorem b2Fn71_phaseC2_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 251
      { ops := m2v2B2FnOps_71, ip := 2265, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_160 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 12 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2283, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 12 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + 0)))))))))))))))))) = 251 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[72]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 72)) (b2_enc_u8_n 72 72 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 26 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 27 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 72, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 58), pack17 (b2v_160 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 72 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_160 c) (b2v_160_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC2_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[32, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 288)) (b2_enc_u16_n 32 1 288 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 29 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 30 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 288, b2v_14 c, (pack17 (b2v_160 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 58)), _, (by rw [c.hColLo]; decide), fitsNum_small 288 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC2_hfmuA_1 c), by rw [b2_colLo_slice c 12 (by decide)]; exact (c.gc_canon 12 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC2_hfmuU_2 c), b2_colLo_slice c 12 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_208 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[92]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 92)) (b2_enc_u8_n 92 92 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 32 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 33 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 92, encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 92 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[56, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 34 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 312)) (b2_enc_u16_n 56 1 312 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 35 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 36 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 312, b2v_14 c, pack17 (b2v_34 c), _, (by rw [c.hColLo]; decide), fitsNum_small 312 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_34 c) (b2v_34_canon c)), by rw [b2_colLo_slice c 13 (by decide)]; exact (c.gc_canon 13 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), b2_colLo_slice c 13 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_209 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[22]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 22)) (b2_enc_u8_n 22 22 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 38 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c56 39 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 22, encodeScriptNum (pack17 (b2v_164 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 22 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[80, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 0 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 336)) (b2_enc_u16_n 80 1 336 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 1 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 2 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 336, b2v_14 c, pack17 (b2v_164 c), _, (by rw [c.hColLo]; decide), fitsNum_small 336 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_164 c) (b2v_164_canon c)), by rw [b2_colLo_slice c 14 (by decide)]; exact (c.gc_canon 14 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_164 c) (b2v_164_canon c)), b2_colLo_slice c 14 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_210 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC2_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 319
      { ops := m2v2B2FnOps_71, ip := 2283, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 12 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2301, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 13 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_32 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_32
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_56 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_56
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 160) + (1 + (1 + (1 + 0)))))))))))))))))) = 319 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[23]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 23)) (b2_enc_u8_n 23 23 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 4 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 5 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 23, encodeScriptNum (pack17 (b2v_164 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 23 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[104, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 360)) (b2_enc_u16_n 104 1 360 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 7 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 8 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 360, b2v_14 c, pack17 (b2v_164 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 360 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_164 c) (b2v_164_canon c)), by rw [b2_colLo_slice c 15 (by decide)]; exact (c.gc_canon 15 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_164 c) (b2v_164_canon c)), b2_colLo_slice c 15 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_211 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[176, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 432)) (b2_enc_u16_n 176 1 432 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 10 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 11 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 432, _, (by rw [c.hColLo]; decide), fitsNum_small 432 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 18 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[40, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 12 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 552)) (b2_enc_u16_n 40 2 552 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 13 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn32_SLICE_PICKA0 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 14 (by decide))) hlk_b2_32 decode_m2v2B2FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 552, _, (by rw [c.hColLo]; decide), fitsNum_small 552 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 23 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[160, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 672)) (b2_enc_u16_n 160 2 672 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[84]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 16 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 12 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 17 (by decide))) hlk_b2_56 decode_m2v2B2FnBody_56 ⟨hcfg, htbl, rfl, rfl, c.colLo, 672, b2v_172 c, c.gc 18, c.gc 23, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 12 EF3.zero, tt.hd 12, tt.tail 13, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColLo]; decide), fitsNum_small 672 (by decide), (b2v_172_canon c), (c.gc_canon 18 (by decide)), (c.gc_canon 23 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 12 (by decide)), by rw [b2_colLo_slice c 28 (by decide)]; exact (c.gc_canon 28 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 28 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_212 c))) rfl
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 18 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 19 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 76)) (b2_enc_u8_n 76 76 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 20 (by decide))) (fitsNum_small 76 (by decide)) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC2_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 217
      { ops := m2v2B2FnOps_71, ip := 2301, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 13 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2320, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_215 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_214 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 14 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_53 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_53
  have hlk_b2_69 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 78) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 37) + (1 + (1 + ((1 + 27) + 0))))))))))))))))))) = 217 by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 21 (by decide))) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 22 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 78)) (b2_enc_u8_n 78 78 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 23 (by decide))) (fitsNum_small 78 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 24 (by decide))) (by decide) (by decide)
  apply b2_fold_2 (y := encodeScriptNum (pack17 EF3.zero)) b2_enc_pack17_zero
  apply b2_fold_4 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 25 (by decide))) hlk_b2_69 decode_m2v2B2FnBody_69 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, ⟨Int.ofNat 1, 0, 0⟩, c.gc 63, EF3.zero, c.gc 63, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), (c.gc_canon 63 (by decide)), b2_ef3_zero_canon, (c.gc_canon 63 (by decide)), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_213 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[101]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 26 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 13 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn53_POP_ALT_PICK5_70 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 27 (by decide))) hlk_b2_53 decode_m2v2B2FnBody_53 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_213 c, (b2TTblList c).getD 13 EF3.zero, tt.hd 13, tt.tail 14, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (b2v_15_canon c), (b2v_213_canon c), (tt.hEnt 13 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_214 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 29 (by decide))) (fitsNum_small 26 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 109)) (b2_enc_u8_n 109 109 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 31 (by decide))) (fitsNum_small 109 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[160, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 32 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 160)) (b2_enc_u8_hi_n 160 160 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 33 (by decide))) (fitsNum_small 160 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 34 (by decide))) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 35 (by decide))) (by decide) (by decide)
  have h12Pb_3 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 32))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 32) (c.gc_canon 32 (by decide)))
  have h12U_4 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 32))) = EF3.mul (b2v_28 c) (c.gc 32) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 32) (c.gc_canon 32 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 32 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 36 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 0, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 0 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 0 (by decide)]; exact (c.gc_canon 32 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 0 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 38 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c57 39 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 25, 15 * (1 * 1) * PNat ^ 2, PNat, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 32)), pack17 (b2v_177 c), _, fitsNum_small 25 (by decide), by unfold PNat; decide, h12Pb_3, (pack17_packedBound (b2v_177 c) (b2v_177_canon c)), rfl, rfl, rfl⟩
  rw [h12U_4, (unpack17_pack17 (b2v_177 c) (b2v_177_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_215 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC2_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 98
      { ops := m2v2B2FnOps_71, ip := 2320, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_215 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_214 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 14 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2338, codeSep := cs,
        stack := ByteArray.mk #[93] :: encodeScriptNum (Int.ofNat 240) :: c.colHi :: encodeScriptNum (pack17 (b2v_216 c)) :: encodeScriptNum (pack17 (b2v_215 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_214 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 14 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 2) + (1 + (1 + ((1 + 37) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + (1 + ((1 + 2) + (1 + (1 + 0)))))))))))))))))) = 98 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 0 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 110)) (b2_enc_u8_n 110 110 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 1 (by decide))) (fitsNum_small 110 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 2 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 3 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colHi, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[120]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 120)) (b2_enc_u8_n 120 120 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 5 (by decide))) (by decide) (by decide)
  have h12Pb_5 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 37))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 37) (c.gc_canon 37 (by decide)))
  have h12U_6 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 37))) = EF3.mul (b2v_28 c) (c.gc 37) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 37) (c.gc_canon 37 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 37 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 6 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 120, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 120 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 5 (by decide)]; exact (c.gc_canon 37 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 5 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 7 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 112)) (b2_enc_u8_n 112 112 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 8 (by decide))) (fitsNum_small 112 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[47]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 47)) (b2_enc_u8_n 47 47 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 10 (by decide))) (fitsNum_small 47 (by decide)) rfl
  have h1a_7 := b2_packedBound_add_1 (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  apply rt_1add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 11 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (packedBound_fitsNum (by unfold PNat; decide) h1a_7.1)
  have hu1a_8 : unpack17 ((pack17 (b2v_137 c)) + 1) = EF3.add (b2v_137 c) EF3.one := by rw [h1a_7.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 12 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 13 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_137 c)) + 1, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 37)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) h1a_7.1), h12Pb_5, rfl, rfl⟩
  rw [h12U_6, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), hu1a_8]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_216 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 14 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 15 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colHi, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 17 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC2_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 246
      { ops := m2v2B2FnOps_71, ip := 2338, codeSep := cs,
        stack := ByteArray.mk #[93] :: encodeScriptNum (Int.ofNat 240) :: c.colHi :: encodeScriptNum (pack17 (b2v_216 c)) :: encodeScriptNum (pack17 (b2v_215 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_214 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 14 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2356, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 144) :: c.colHi :: encodeScriptNum (pack17 (b2v_28 c)) :: encodeScriptNum (pack17 (b2v_218 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_217 c)) :: encodeScriptNum (pack17 (b2v_214 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 15 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_20 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_20
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  apply rt_cast_cost (show ((1 + 162) + (1 + (1 + (1 + (1 + (1 + ((1 + 2) + (1 + (1 + ((1 + 37) + (1 + (1 + ((1 + 27) + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))) = 246 by decide)
  rw [tt.hSplit 14 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn20_SLICE_ENC4_POP_71 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 18 (by decide))) hlk_b2_20 decode_m2v2B2FnBody_20 ⟨hcfg, htbl, rfl, rfl, c.colHi, 240, b2v_173 c, b2v_215 c, b2v_216 c, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 14 EF3.zero, tt.hd 14, tt.tail 15, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 240 (by decide), (b2v_173_canon c), (b2v_215_canon c), (b2v_216_canon c), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 14 (by decide)), by rw [b2_colHi_slice c 10 (by decide)]; exact (c.gc_canon 42 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 10 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_217 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[27]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 19 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 27)) (b2_enc_u8_n 27 27 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 20 (by decide))) (fitsNum_small 27 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 110)) (b2_enc_u8_n 110 110 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 22 (by decide))) (fitsNum_small 110 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 23 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 24 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colHi, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 26 (by decide))) (by decide) (by decide)
  have h12Pb_9 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 33))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 33) (c.gc_canon 33 (by decide)))
  have h12U_10 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 33))) = EF3.mul (b2v_28 c) (c.gc 33) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 33) (c.gc_canon 33 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 33 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 27 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 24, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 24 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 1 (by decide)]; exact (c.gc_canon 33 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 1 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 29 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 30 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 26, 15 * (1 * 1) * PNat ^ 2, PNat, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 33)), pack17 (b2v_177 c), _, fitsNum_small 26 (by decide), by unfold PNat; decide, h12Pb_9, (pack17_packedBound (b2v_177 c) (b2v_177_canon c)), rfl, rfl, rfl⟩
  rw [h12U_10, (unpack17_pack17 (b2v_177 c) (b2v_177_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_218 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 111)) (b2_enc_u8_n 111 111 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 32 (by decide))) (fitsNum_small 111 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[162, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 162)) (b2_enc_u8_hi_n 162 162 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 34 (by decide))) (fitsNum_small 162 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[144, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 144)) (b2_enc_u8_hi_n 144 144 rfl (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC2_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 586
      { ops := m2v2B2FnOps_71, ip := 2356, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 144) :: c.colHi :: encodeScriptNum (pack17 (b2v_28 c)) :: encodeScriptNum (pack17 (b2v_218 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_217 c)) :: encodeScriptNum (pack17 (b2v_214 c)) :: encodeScriptNum (pack17 (b2v_212 c)) :: encodeScriptNum (pack17 (b2v_211 c)) :: encodeScriptNum (pack17 (b2v_210 c)) :: encodeScriptNum (pack17 (b2v_209 c)) :: encodeScriptNum (pack17 (b2v_208 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 15 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2374, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 6) :: encodeScriptNum (pack17 (b2v_220 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_3 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_3
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1 + ((1 + 37) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 470) + (1 + 0)))))))))))))))))) = 586 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 36 (by decide))) (by decide) (by decide)
  have h12Pb_11 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 38))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 38) (c.gc_canon 38 (by decide)))
  have h12U_12 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 38))) = EF3.mul (b2v_28 c) (c.gc 38) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 38) (c.gc_canon 38 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 38 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 37 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 144, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 144 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 6 (by decide)]; exact (c.gc_canon 38 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 6 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[113]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 38 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 113)) (b2_enc_u8_n 113 113 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c58 39 (by decide))) (fitsNum_small 113 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 0 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 1 (by decide))) (fitsNum_small 48 (by decide)) rfl
  apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 2 (by decide)))
  have haddk_13 := b2_packedBound_add_nat 9 (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 3 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (fitsNum_small 9 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) haddk_13.1)
  have huaddk_14 : unpack17 ((pack17 (b2v_137 c)) + Int.ofNat 9) = EF3.add (b2v_137 c) ⟨Int.ofNat 9, 0, 0⟩ := by rw [haddk_13.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 4 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 5 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_137 c)) + Int.ofNat 9, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 38)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) haddk_13.1), h12Pb_11, rfl, rfl⟩
  rw [h12U_12, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), huaddk_14]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_219 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[162, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 162)) (b2_enc_u8_hi_n 162 162 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 7 (by decide))) (fitsNum_small 162 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[8, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 264)) (b2_enc_u16_n 8 1 264 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 9 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 10 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 264, _, (by rw [c.hColHi]; decide), fitsNum_small 264 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 11 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[97]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 11 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 15 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn3_ENC4_LOGUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 12 (by decide))) hlk_b2_3 decode_m2v2B2FnBody_3 ⟨hcfg, htbl, rfl, rfl, b2v_173 c, b2v_218 c, b2v_219 c, c.gc 43, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 15 EF3.zero, b2v_208 c, b2v_209 c, b2v_210 c, b2v_211 c, b2v_212 c, b2v_214 c, b2v_217 c, c.lam, tt.hd 15, tt.tail 16, _, _, (b2v_173_canon c), (b2v_218_canon c), (b2v_219_canon c), (c.gc_canon 43 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 15 (by decide)), (b2v_208_canon c), (b2v_209_canon c), (b2v_210_canon c), (b2v_211_canon c), (b2v_212_canon c), (b2v_214_canon c), (b2v_217_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_220 c))) rfl
  apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 13 (by decide)))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC2_c6 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 50
      { ops := m2v2B2FnOps_71, ip := 2374, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 6) :: encodeScriptNum (pack17 (b2v_220 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2376, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_28 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_28
  apply rt_cast_cost (show (1 + ((1 + 48) + 0)) = 50 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 14 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn28_PICK_FMA_PICK5B_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 15 (by decide))) hlk_b2_28 decode_m2v2B2FnBody_28 ⟨hcfg, htbl, rfl, rfl, rfl, 6, 1, 1, PNat, pack17 (b2v_220 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero), pack17 (b2v_207 c), encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 6 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_220 c) (b2v_220_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 3 (by decide))), (pack17_packedBound (b2v_207 c) (b2v_207_canon c)), rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_207 c) (b2v_207_canon c)), (unpack17_pack17 (b2v_220 c) (b2v_220_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 3 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_221 c))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 1767
      { ops := m2v2B2FnOps_71, ip := 2265, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_160 c)) :: encodeScriptNum (pack17 (b2v_207 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 12 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2376, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (251 + (319 + (217 + (98 + (246 + (586 + 50)))))) = 1767 by decide)
  apply runsTo_trans (b2Fn71_phaseC2_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC2_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC2_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC2_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC2_c4 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC2_c5 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC2_c6 c hcfg htbl hact tt rest alt)

private theorem b2l_phaseC3_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 59))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 59) (c.gc_canon 59 (by decide)))
private theorem b2l_phaseC3_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 59))) := sc_packedBound_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC3_hfmuM_0 c)
private theorem b2l_phaseC3_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 59))) = EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (c.gc 59)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC3_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 59) (c.gc_canon 59 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 59) (c.gc_canon 59 (by decide)))]
private theorem b2Fn71_phaseC3_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 251
      { ops := m2v2B2FnOps_71, ip := 2376, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2394, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + 0)))))))))))))))))) = 251 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 71)) (b2_enc_u8_n 71 71 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 17 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 18 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 71, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 59), pack17 (b2v_34 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 71 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 59) (c.gc_canon 59 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_34 c) (b2v_34_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC3_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[128, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 19 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 384)) (b2_enc_u16_n 128 1 384 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 20 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 21 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 384, b2v_14 c, (pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 59)), _, (by rw [c.hColLo]; decide), fitsNum_small 384 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC3_hfmuA_1 c), by rw [b2_colLo_slice c 16 (by decide)]; exact (c.gc_canon 16 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC3_hfmuU_2 c), b2_colLo_slice c 16 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_222 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[20]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 22 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 20)) (b2_enc_u8_n 20 20 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 23 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 24 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 20, encodeScriptNum (pack17 (b2v_167 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 20 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[152, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 408)) (b2_enc_u16_n 152 1 408 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 26 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 27 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 408, b2v_14 c, pack17 (b2v_167 c), _, (by rw [c.hColLo]; decide), fitsNum_small 408 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_167 c) (b2v_167_canon c)), by rw [b2_colLo_slice c 17 (by decide)]; exact (c.gc_canon 17 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_167 c) (b2v_167_canon c)), b2_colLo_slice c 17 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_223 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[21]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 21)) (b2_enc_u8_n 21 21 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 29 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 30 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 21, encodeScriptNum (pack17 (b2v_167 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 21 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[176, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 432)) (b2_enc_u16_n 176 1 432 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 32 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 33 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 432, b2v_14 c, pack17 (b2v_167 c), _, (by rw [c.hColLo]; decide), fitsNum_small 432 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_167 c) (b2v_167_canon c)), by rw [b2_colLo_slice c 18 (by decide)]; exact (c.gc_canon 18 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_167 c) (b2v_167_canon c)), b2_colLo_slice c 18 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_224 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC3_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 319
      { ops := m2v2B2FnOps_71, ip := 2394, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2412, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 108) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 17 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_6 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_6
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_56 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_56
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 160) + (1 + (1 + (1 + 0)))))))))))))))))) = 319 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[23]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 34 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 23)) (b2_enc_u8_n 23 23 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 35 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 36 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 23, encodeScriptNum (pack17 (b2v_164 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 23 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[200, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 456)) (b2_enc_u16_n 200 1 456 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 38 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c59 39 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 456, b2v_14 c, pack17 (b2v_164 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 456 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_164 c) (b2v_164_canon c)), by rw [b2_colLo_slice c 19 (by decide)]; exact (c.gc_canon 19 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_164 c) (b2v_164_canon c)), b2_colLo_slice c 19 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_225 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[208, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 0 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 720)) (b2_enc_u16_n 208 2 720 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 1 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn6_SLICE_PICK9E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 2 (by decide))) hlk_b2_6 decode_m2v2B2FnBody_6 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colHi, 720, _, (by rw [c.hColLo]; decide), fitsNum_small 720 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 30 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[72]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 72)) (b2_enc_u8_n 72 72 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 4 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 5 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 72, _, (by rw [c.hColHi]; decide), fitsNum_small 72 (by decide), rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 3 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[192, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 192)) (b2_enc_u8_hi_n 192 192 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[84]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 7 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 16 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 8 (by decide))) hlk_b2_56 decode_m2v2B2FnBody_56 ⟨hcfg, htbl, rfl, rfl, c.colHi, 192, b2v_172 c, c.gc 30, c.gc 35, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 16 EF3.zero, tt.hd 16, tt.tail 17, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 192 (by decide), (b2v_172_canon c), (c.gc_canon 30 (by decide)), (c.gc_canon 35 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 16 (by decide)), by rw [b2_colHi_slice c 8 (by decide)]; exact (c.gc_canon 40 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 8 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_226 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 10 (by decide))) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[108]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 108)) (b2_enc_u8_n 108 108 rfl (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC3_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 165
      { ops := m2v2B2FnOps_71, ip := 2412, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 108) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 17 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2437, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_228 c)) :: encodeScriptNum (pack17 (b2v_227 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 17 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + ((1 + 37) + (1 + (1 + ((1 + 27) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 37) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + 0))))))))))))))))))))))))) = 165 by decide)
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 12 (by decide))) (fitsNum_small 108 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[159, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 13 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 159)) (b2_enc_u8_hi_n 159 159 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 14 (by decide))) (fitsNum_small 159 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 16 (by decide))) (by decide) (by decide)
  have h12Pb_3 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 34))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 34) (c.gc_canon 34 (by decide)))
  have h12U_4 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 34))) = EF3.mul (b2v_28 c) (c.gc 34) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 34) (c.gc_canon 34 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 34 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 17 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 48, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 48 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 2 (by decide)]; exact (c.gc_canon 34 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 2 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 110)) (b2_enc_u8_n 110 110 rfl (by decide) (by decide))
  apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 19 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 20 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 110, 15 * (1 * 1) * PNat ^ 2, PNat, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 34)), pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), _, fitsNum_small 110 (by decide), by unfold PNat; decide, h12Pb_3, (pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), rfl, rfl, rfl⟩
  rw [h12U_4, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_227 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 109)) (b2_enc_u8_n 109 109 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 22 (by decide))) (fitsNum_small 109 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[160, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 160)) (b2_enc_u8_hi_n 160 160 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 24 (by decide))) (fitsNum_small 160 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[168, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 168)) (b2_enc_u8_hi_n 168 168 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 26 (by decide))) (by decide) (by decide)
  have h12Pb_5 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 39))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 39) (c.gc_canon 39 (by decide)))
  have h12U_6 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 39))) = EF3.mul (b2v_28 c) (c.gc 39) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 39) (c.gc_canon 39 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 39 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 27 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 168, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 168 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 7 (by decide)]; exact (c.gc_canon 39 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 7 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 111)) (b2_enc_u8_n 111 111 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 29 (by decide))) (fitsNum_small 111 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 31 (by decide))) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[47]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 32 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 47)) (b2_enc_u8_n 47 47 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 33 (by decide))) (fitsNum_small 47 (by decide)) rfl
  have haddp_7 : PackedBound ((PNat) + (PNat)) ((pack17 (b2v_178 c)) + (pack17 (b2v_137 c))) := sc_packedBound_add (pack17_packedBound (b2v_178 c) (b2v_178_canon c)) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  have huadd_8 : unpack17 ((pack17 (b2v_178 c)) + (pack17 (b2v_137 c))) = EF3.add (b2v_178 c) (b2v_137 c) := by rw [sc_unpack17_add (pack17_packedBound (b2v_178 c) (b2v_178_canon c)) (pack17_packedBound (b2v_137 c) (b2v_137_canon c)) (by unfold PNat; decide), (unpack17_pack17 (b2v_178 c) (b2v_178_canon c)), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 34 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_178 c) (b2v_178_canon c))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_7)
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 35 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 36 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_178 c)) + (pack17 (b2v_137 c)), m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 39)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) haddp_7), h12Pb_5, rfl, rfl⟩
  rw [h12U_6, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), huadd_8]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_228 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC3_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 245
      { ops := m2v2B2FnOps_71, ip := 2437, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_228 c)) :: encodeScriptNum (pack17 (b2v_227 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 17 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2456, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_231 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_230 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 18 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_10 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_10
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  have hlk_b2_53 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_53
  have hlk_b2_69 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  apply rt_cast_cost (show (1 + (1 + ((1 + 26) + (1 + ((1 + 78) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + (1 + ((1 + 2) + (1 + (1 + ((1 + 37) + (1 + (1 + ((1 + 27) + 0))))))))))))))))))) = 245 by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[160, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 160)) (b2_enc_u8_hi_n 160 160 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 38 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn10_PICK_SLICE288 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c60 39 (by decide))) hlk_b2_10 decode_m2v2B2FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 160, c.colHi, _, fitsNum_small 160 (by decide), rfl, (by rw [c.hColHi]; decide), rfl, rfl⟩
  rw [b2_colHi_slice c 12 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 0 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 1 (by decide))) hlk_b2_69 decode_m2v2B2FnBody_69 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_173 c, b2v_227 c, b2v_228 c, c.gc 44, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_173_canon c), (b2v_227_canon c), (b2v_228_canon c), (c.gc_canon 44 (by decide)), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_229 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[101]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 2 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 17 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn53_POP_ALT_PICK5_70 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 3 (by decide))) hlk_b2_53 decode_m2v2B2FnBody_53 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_229 c, (b2TTblList c).getD 17 EF3.zero, tt.hd 17, tt.tail 18, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (b2v_15_canon c), (b2v_229_canon c), (tt.hEnt 17 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_230 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 5 (by decide))) (fitsNum_small 26 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[109]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 109)) (b2_enc_u8_n 109 109 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 7 (by decide))) (fitsNum_small 109 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 8 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 9 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colLo, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[184, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 10 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 696)) (b2_enc_u16_n 184 2 696 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 11 (by decide))) (by decide) (by decide)
  have h12Pb_9 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 29))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 29) (c.gc_canon 29 (by decide)))
  have h12U_10 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 29))) = EF3.mul (b2v_28 c) (c.gc 29) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 29) (c.gc_canon 29 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 29 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 12 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 696, 1, pack17 (b2v_28 c), _, (by rw [c.hColLo]; decide), fitsNum_small 696 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colLo_slice c 29 (by decide)]; exact (c.gc_canon 29 (by decide)), rfl, rfl⟩
  rw [b2_colLo_slice c 29 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 13 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 111)) (b2_enc_u8_n 111 111 rfl (by decide) (by decide))
  apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 14 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 15 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 111, 15 * (1 * 1) * PNat ^ 2, PNat, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 29)), pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), _, fitsNum_small 111 (by decide), by unfold PNat; decide, h12Pb_9, (pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), rfl, rfl, rfl⟩
  rw [h12U_10, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_231 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC3_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 96
      { ops := m2v2B2FnOps_71, ip := 2456, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_231 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_230 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 18 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2474, codeSep := cs,
        stack := ByteArray.mk #[67] :: encodeScriptNum (pack17 (b2v_232 c)) :: encodeScriptNum (pack17 (b2v_231 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_230 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 18 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_12 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_12
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 2) + (1 + (1 + ((1 + 37) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + (1 + 0)))))))))))))))))) = 96 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 110)) (b2_enc_u8_n 110 110 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 17 (by decide))) (fitsNum_small 110 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 18 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 19 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colHi, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[104, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 20 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 360)) (b2_enc_u16_n 104 1 360 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 21 (by decide))) (by decide) (by decide)
  have h12Pb_11 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 47))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 47) (c.gc_canon 47 (by decide)))
  have h12U_12 : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 47))) = EF3.mul (b2v_28 c) (c.gc 47) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 47) (c.gc_canon 47 (by decide))), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), unpack17_pack17 _ (c.gc_canon 47 (by decide))]
  apply rt_invoke cert_m2v2_b2Fn12_SLICE_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 22 (by decide))) hlk_b2_12 decode_m2v2B2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 360, 1, pack17 (b2v_28 c), _, (by rw [c.hColHi]; decide), fitsNum_small 360 (by decide), by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), by rw [b2_colHi_slice c 15 (by decide)]; exact (c.gc_canon 47 (by decide)), rfl, rfl⟩
  rw [b2_colHi_slice c 15 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 112)) (b2_enc_u8_n 112 112 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 24 (by decide))) (fitsNum_small 112 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 26 (by decide))) (fitsNum_small 26 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 27 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 28 (by decide))) (fitsNum_small 48 (by decide)) rfl
  have haddp_13 : PackedBound ((PNat) + (PNat)) ((pack17 (b2v_178 c)) + (pack17 (b2v_137 c))) := sc_packedBound_add (pack17_packedBound (b2v_178 c) (b2v_178_canon c)) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  have huadd_14 : unpack17 ((pack17 (b2v_178 c)) + (pack17 (b2v_137 c))) = EF3.add (b2v_178 c) (b2v_137 c) := by rw [sc_unpack17_add (pack17_packedBound (b2v_178 c) (b2v_178_canon c)) (pack17_packedBound (b2v_137 c) (b2v_137_canon c)) (by unfold PNat; decide), (unpack17_pack17 (b2v_178 c) (b2v_178_canon c)), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 29 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_178 c) (b2v_178_canon c))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_13)
  have h1a_15 := b2_packedBound_add_1 haddp_13
  apply rt_1add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 30 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_13) (packedBound_fitsNum (by unfold PNat; decide) h1a_15.1)
  have hu1a_16 : unpack17 (((pack17 (b2v_178 c)) + (pack17 (b2v_137 c))) + 1) = EF3.add (EF3.add (b2v_178 c) (b2v_137 c)) EF3.one := by rw [h1a_15.2 (by unfold PNat; decide), huadd_14]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 31 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 32 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 3, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), ((pack17 (b2v_178 c)) + (pack17 (b2v_137 c))) + 1, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (c.gc 47)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) h1a_15.1), h12Pb_11, rfl, rfl⟩
  rw [h12U_12, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), hu1a_16]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_232 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 33 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC3_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 694
      { ops := m2v2B2FnOps_71, ip := 2474, codeSep := cs,
        stack := ByteArray.mk #[67] :: encodeScriptNum (pack17 (b2v_232 c)) :: encodeScriptNum (pack17 (b2v_231 c)) :: encodeScriptNum (pack17 (b2v_173 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_230 c)) :: encodeScriptNum (pack17 (b2v_226 c)) :: encodeScriptNum (pack17 (b2v_225 c)) :: encodeScriptNum (pack17 (b2v_224 c)) :: encodeScriptNum (pack17 (b2v_223 c)) :: encodeScriptNum (pack17 (b2v_222 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 18 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2492, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_235 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_3 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_3
  have hlk_b2_18 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  have hlk_b2_20 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_20
  have hlk_b2_24 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  apply rt_cast_cost (show ((1 + 2) + (1 + (1 + ((1 + 162) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 42) + (1 + (1 + (1 + ((1 + 470) + 0)))))))))))))))))) = 694 by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 34 (by decide))) hlk_b2_24 decode_m2v2B2FnBody_24 ⟨hcfg, rfl, rfl, rfl, c.colHi, _, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[224, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 480)) (b2_enc_u16_n 224 1 480 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 36 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 18 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn20_SLICE_ENC4_POP_71 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 37 (by decide))) hlk_b2_20 decode_m2v2B2FnBody_20 ⟨hcfg, htbl, rfl, rfl, c.colHi, 480, b2v_173 c, b2v_231 c, b2v_232 c, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 18 EF3.zero, tt.hd 18, tt.tail 19, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 480 (by decide), (b2v_173_canon c), (b2v_231_canon c), (b2v_232_canon c), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 18 (by decide)), by rw [b2_colHi_slice c 20 (by decide)]; exact (c.gc_canon 52 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 20 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_233 c))) rfl
  apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 38 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c61 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 0 (by decide))) (fitsNum_small 26 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[39]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 1 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 39)) (b2_enc_u8_n 39 39 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 2 (by decide))) (fitsNum_small 39 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[113]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 113)) (b2_enc_u8_n 113 113 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 4 (by decide))) (fitsNum_small 113 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[59]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 6 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 7 (by decide))) hlk_b2_18 decode_m2v2B2FnBody_18 ⟨hcfg, htbl, rfl, rfl, rfl, 48, 1, 1, PNat, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), pack17 (b2v_137 c), pack17 (b2v_151 c), _, fitsNum_small 48 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_137 c) (b2v_137_canon c)), (pack17_packedBound (b2v_151 c) (b2v_151_canon c)), rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_151 c) (b2v_151_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_234 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 86)) (b2_enc_u8_n 86 86 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 9 (by decide))) (fitsNum_small 86 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[97]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 10 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 19 (by decide)]
  apply b2_fold_4 (y := encodeScriptNum (pack17 ⟨Int.ofNat 4, 0, 0⟩)) (b2_enc_pack17_nat 4 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn3_ENC4_LOGUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 11 (by decide))) hlk_b2_3 decode_m2v2B2FnBody_3 ⟨hcfg, htbl, rfl, rfl, ⟨Int.ofNat 4, 0, 0⟩, b2v_176 c, b2v_234 c, c.gc 57, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 19 EF3.zero, b2v_222 c, b2v_223 c, b2v_224 c, b2v_225 c, b2v_226 c, b2v_230 c, b2v_233 c, c.lam, tt.hd 19, tt.tail 20, _, _, (b2_ef3_nat_canon 4 (by unfold PNat; decide)), (b2v_176_canon c), (b2v_234_canon c), (c.gc_canon 57 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 19 (by decide)), (b2v_222_canon c), (b2v_223_canon c), (b2v_224_canon c), (b2v_225_canon c), (b2v_226_canon c), (b2v_230_canon c), (b2v_233_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_235 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC3_c6 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 51
      { ops := m2v2B2FnOps_71, ip := 2492, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_235 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2495, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_28 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_28
  apply rt_cast_cost (show (1 + (1 + ((1 + 48) + 0))) = 51 by decide)
  apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 12 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 13 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn28_PICK_FMA_PICK5B_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 14 (by decide))) hlk_b2_28 decode_m2v2B2FnBody_28 ⟨hcfg, htbl, rfl, rfl, rfl, 7, 1, 1, PNat, pack17 (b2v_235 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero), pack17 (b2v_221 c), encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 7 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_235 c) (b2v_235_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 4 (by decide))), (pack17_packedBound (b2v_221 c) (b2v_221_canon c)), rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_221 c) (b2v_221_canon c)), (unpack17_pack17 (b2v_235 c) (b2v_235_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 4 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_236 c))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 1821
      { ops := m2v2B2FnOps_71, ip := 2376, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_221 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 16 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2495, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (251 + (319 + (165 + (245 + (96 + (694 + 51)))))) = 1821 by decide)
  apply runsTo_trans (b2Fn71_phaseC3_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC3_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC3_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC3_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC3_c4 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC3_c5 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC3_c6 c hcfg htbl hact tt rest alt)

private theorem b2l_phaseC4_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 60))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 60) (c.gc_canon 60 (by decide)))
private theorem b2l_phaseC4_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 60))) := sc_packedBound_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC4_hfmuM_0 c)
private theorem b2l_phaseC4_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 60))) = EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (c.gc 60)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC4_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 60) (c.gc_canon 60 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 60) (c.gc_canon 60 (by decide)))]
private theorem b2l_phaseC4_hmuPb_5 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_140 c) (b2v_140_canon c))
private theorem b2l_phaseC4_hmuU_6 (c : B2Ctx) : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c))) = EF3.mul (b2v_28 c) (b2v_140 c) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_140 c) (b2v_140_canon c)), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_140 c) (b2v_140_canon c))]
private theorem b2l_phaseC4_hmuPb_9 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_141 c))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_141 c) (b2v_141_canon c))
private theorem b2l_phaseC4_hmuU_10 (c : B2Ctx) : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_141 c))) = EF3.mul (b2v_28 c) (b2v_141 c) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_141 c) (b2v_141_canon c)), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_141 c) (b2v_141_canon c))]
private theorem b2Fn71_phaseC4_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 251
      { ops := m2v2B2FnOps_71, ip := 2495, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2513, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + 0)))))))))))))))))) = 251 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 70)) (b2_enc_u8_n 70 70 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 16 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 17 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 70, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 60), pack17 (b2v_34 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 70 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 60) (c.gc_canon 60 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_34 c) (b2v_34_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC4_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[224, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 480)) (b2_enc_u16_n 224 1 480 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 19 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 20 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 480, b2v_14 c, (pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 60)), _, (by rw [c.hColLo]; decide), fitsNum_small 480 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC4_hfmuA_1 c), by rw [b2_colLo_slice c 20 (by decide)]; exact (c.gc_canon 20 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC4_hfmuU_2 c), b2_colLo_slice c 20 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_237 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[21]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 21)) (b2_enc_u8_n 21 21 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 22 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 23 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 21, encodeScriptNum (pack17 (b2v_164 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 21 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[248, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 24 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 504)) (b2_enc_u16_n 248 1 504 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 25 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 26 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 504, b2v_14 c, pack17 (b2v_164 c), _, (by rw [c.hColLo]; decide), fitsNum_small 504 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_164 c) (b2v_164_canon c)), by rw [b2_colLo_slice c 21 (by decide)]; exact (c.gc_canon 21 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_164 c) (b2v_164_canon c)), b2_colLo_slice c 21 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_238 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 27 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 28 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 29 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 24, encodeScriptNum (pack17 (b2v_161 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 24 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[16, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 528)) (b2_enc_u16_n 16 2 528 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 31 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 32 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 528, b2v_14 c, pack17 (b2v_161 c), _, (by rw [c.hColLo]; decide), fitsNum_small 528 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_161 c) (b2v_161_canon c)), by rw [b2_colLo_slice c 22 (by decide)]; exact (c.gc_canon 22 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_161 c) (b2v_161_canon c)), b2_colLo_slice c 22 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_239 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC4_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 319
      { ops := m2v2B2FnOps_71, ip := 2513, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2531, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_176 c)) :: encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 21 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_6 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_6
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_56 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_56
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 160) + (1 + (1 + (1 + 0)))))))))))))))))) = 319 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 34 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 35 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 25, encodeScriptNum (pack17 (b2v_161 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 25 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[40, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 552)) (b2_enc_u16_n 40 2 552 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 37 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 38 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 552, b2v_14 c, pack17 (b2v_161 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 552 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_161 c) (b2v_161_canon c)), by rw [b2_colLo_slice c 23 (by decide)]; exact (c.gc_canon 23 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_161 c) (b2v_161_canon c)), b2_colLo_slice c 23 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_240 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[232, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c62 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 744)) (b2_enc_u16_n 232 2 744 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 0 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn6_SLICE_PICK9E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 1 (by decide))) hlk_b2_6 decode_m2v2B2FnBody_6 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colHi, 744, _, (by rw [c.hColLo]; decide), fitsNum_small 744 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 31 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 96)) (b2_enc_u8_n 96 96 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 3 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 4 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 96, _, (by rw [c.hColHi]; decide), fitsNum_small 96 (by decide), rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 4 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[216, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 216)) (b2_enc_u8_hi_n 216 216 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[84]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 6 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 20 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 7 (by decide))) hlk_b2_56 decode_m2v2B2FnBody_56 ⟨hcfg, htbl, rfl, rfl, c.colHi, 216, b2v_172 c, c.gc 31, c.gc 36, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 20 EF3.zero, tt.hd 20, tt.tail 21, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 216 (by decide), (b2v_172_canon c), (c.gc_canon 31 (by decide)), (c.gc_canon 36 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 20 (by decide)), by rw [b2_colHi_slice c 9 (by decide)]; exact (c.gc_canon 41 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 9 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_241 c))) rfl
  apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 8 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 10 (by decide))) (fitsNum_small 24 (by decide)) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC4_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 198
      { ops := m2v2B2FnOps_71, ip := 2531, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_176 c)) :: encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 21 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2549, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_138 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_244 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 22 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_17 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_17
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  have hlk_b2_69 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + (1 + (1 + (1 + ((1 + 78) + (1 + ((1 + 63) + (1 + (1 + 0)))))))))))))))))) = 198 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[36]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 36)) (b2_enc_u8_n 36 36 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 12 (by decide))) (fitsNum_small 36 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 13 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 111)) (b2_enc_u8_n 111 111 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 14 (by decide))) (fitsNum_small 111 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[46]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 46)) (b2_enc_u8_n 46 46 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 16 (by decide))) (fitsNum_small 46 (by decide)) rfl
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 17 (by decide)))
  have haddk_3 := b2_packedBound_add_nat 8 (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 18 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (fitsNum_small 8 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) haddk_3.1)
  have huaddk_4 : unpack17 ((pack17 (b2v_137 c)) + Int.ofNat 8) = EF3.add (b2v_137 c) ⟨Int.ofNat 8, 0, 0⟩ := by rw [haddk_3.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 19 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 20 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, PNat, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_137 c)) + Int.ofNat 8, pack17 (b2v_159 c), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) haddk_3.1), (pack17_packedBound (b2v_159 c) (b2v_159_canon c)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_159 c) (b2v_159_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), huaddk_4]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_242 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[83]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 83)) (b2_enc_u8_n 83 83 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 22 (by decide))) (fitsNum_small 83 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 23 (by decide))) (by decide) (by decide)
  apply b2_fold_4 (y := encodeScriptNum (pack17 ⟨Int.ofNat 4, 0, 0⟩)) (b2_enc_pack17_nat 4 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 24 (by decide))) hlk_b2_69 decode_m2v2B2FnBody_69 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, ⟨Int.ofNat 4, 0, 0⟩, b2v_176 c, b2v_242 c, c.gc 58, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2_ef3_nat_canon 4 (by unfold PNat; decide)), (b2v_176_canon c), (b2v_242_canon c), (c.gc_canon 58 (by decide)), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_243 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[116]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 25 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 21 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn17_POP_PICK5_70_3_2E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 26 (by decide))) hlk_b2_17 decode_m2v2B2FnBody_17 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_243 c, (b2TTblList c).getD 21 EF3.zero, tt.hd 21, tt.tail 22, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_136 c)), _, _, (b2v_15_canon c), (b2v_243_canon c), (tt.hEnt 21 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_8 (y := encodeScriptNum (pack17 (b2v_244 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 27 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 28 (by decide))) (fitsNum_small 45 (by decide)) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC4_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 230
      { ops := m2v2B2FnOps_71, ip := 2549, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_138 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_244 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 22 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2567, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 46) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_246 c)) :: encodeScriptNum (pack17 (b2v_244 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 23 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_03 := m2v2B2_lk_fn49 htbl
  have hlk_b2_29 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_29
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + (1 + (1 + ((1 + 162) + (1 + 0)))))))))))))))))) = 230 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 29 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 112)) (b2_enc_u8_n 112 112 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 30 (by decide))) (fitsNum_small 112 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 32 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 33 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 34 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_140 c) (b2v_140_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[114]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 114)) (b2_enc_u8_n 114 114 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 36 (by decide))) (fitsNum_small 114 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[49]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 49)) (b2_enc_u8_n 49 49 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 38 (by decide))) (fitsNum_small 49 (by decide)) rfl
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c63 39 (by decide)))
  have haddk_7 := b2_packedBound_add_nat 8 (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 0 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (fitsNum_small 8 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) haddk_7.1)
  have huaddk_8 : unpack17 ((pack17 (b2v_137 c)) + Int.ofNat 8) = EF3.add (b2v_137 c) ⟨Int.ofNat 8, 0, 0⟩ := by rw [haddk_7.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 1 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 2 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_137 c)) + Int.ofNat 8, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) haddk_7.1), (b2l_phaseC4_hmuPb_5 c), rfl, rfl⟩
  rw [(b2l_phaseC4_hmuU_6 c), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), huaddk_8]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_245 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[89]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 89)) (b2_enc_u8_n 89 89 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[114]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 4 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 22 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn29_PICK_ENC5_POP_71_3_2F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 5 (by decide))) hlk_b2_29 decode_m2v2B2FnBody_29 ⟨hcfg, htbl, rfl, rfl, 89, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_138 c, b2v_245 c, c.gc 55, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, b2v_15 c, (b2TTblList c).getD 22 EF3.zero, tt.hd 22, tt.tail 23, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_136 c)), _, _, fitsNum_small 89 (by decide), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_138_canon c), (b2v_245_canon c), (c.gc_canon 55 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2v_15_canon c), (tt.hEnt 22 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_8 (y := encodeScriptNum (pack17 (b2v_246 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[46]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 46)) (b2_enc_u8_n 46 46 rfl (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC4_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 164
      { ops := m2v2B2FnOps_71, ip := 2567, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 46) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_246 c)) :: encodeScriptNum (pack17 (b2v_244 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 23 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2585, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_248 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_246 c)) :: encodeScriptNum (pack17 (b2v_244 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 23 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_03 := m2v2B2_lk_fn49 htbl
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  have hlk_b2_70 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_70
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + (1 + (1 + (1 + ((1 + 96) + 0)))))))))))))))))) = 164 by decide)
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 7 (by decide))) (fitsNum_small 46 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[113]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 113)) (b2_enc_u8_n 113 113 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 9 (by decide))) (fitsNum_small 113 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 10 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 11 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 12 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 13 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_141 c) (b2v_141_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[115]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 115)) (b2_enc_u8_n 115 115 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 15 (by decide))) (fitsNum_small 115 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[50]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 50)) (b2_enc_u8_n 50 50 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 17 (by decide))) (fitsNum_small 50 (by decide)) rfl
  have h1a_11 := b2_packedBound_add_1 (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  apply rt_1add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 18 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (packedBound_fitsNum (by unfold PNat; decide) h1a_11.1)
  have hu1a_12 : unpack17 ((pack17 (b2v_137 c)) + 1) = EF3.add (b2v_137 c) EF3.one := by rw [h1a_11.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 19 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 20 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_137 c)) + 1, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_141 c)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) h1a_11.1), (b2l_phaseC4_hmuPb_9 c), rfl, rfl⟩
  rw [(b2l_phaseC4_hmuU_10 c), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), hu1a_12]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_247 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[97]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 97)) (b2_enc_u8_n 97 97 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 22 (by decide))) (fitsNum_small 97 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[83]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 23 (by decide))) (by decide) (by decide)
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn70_ENC5_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 24 (by decide))) hlk_b2_70 decode_m2v2B2FnBody_70 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_138 c, b2v_247 c, b2v_45 c, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_138_canon c), (b2v_247_canon c), (b2v_45_canon c), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_248 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC4_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 441
      { ops := m2v2B2FnOps_71, ip := 2585, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_248 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_246 c)) :: encodeScriptNum (pack17 (b2v_244 c)) :: encodeScriptNum (pack17 (b2v_241 c)) :: encodeScriptNum (pack17 (b2v_240 c)) :: encodeScriptNum (pack17 (b2v_239 c)) :: encodeScriptNum (pack17 (b2v_238 c)) :: encodeScriptNum (pack17 (b2v_237 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 23 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2590, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 24 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_28 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_28
  have hlk_b2_44 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_44
  apply rt_cast_cost (show (1 + ((1 + 388) + (1 + (1 + ((1 + 48) + 0))))) = 441 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[102]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 25 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 23 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn44_LOGUP_GROUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 26 (by decide))) hlk_b2_44 decode_m2v2B2FnBody_44 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_248 c, (b2TTblList c).getD 23 EF3.zero, b2v_237 c, b2v_238 c, b2v_239 c, b2v_240 c, b2v_241 c, b2v_244 c, b2v_246 c, c.lam, tt.hd 23, tt.tail 24, _, _, (b2v_15_canon c), (b2v_248_canon c), (tt.hEnt 23 (by decide)), (b2v_237_canon c), (b2v_238_canon c), (b2v_239_canon c), (b2v_240_canon c), (b2v_241_canon c), (b2v_244_canon c), (b2v_246_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_249 c))) rfl
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 27 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 28 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn28_PICK_FMA_PICK5B_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 29 (by decide))) hlk_b2_28 decode_m2v2B2FnBody_28 ⟨hcfg, htbl, rfl, rfl, rfl, 8, 1, 1, PNat, pack17 (b2v_249 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero), pack17 (b2v_236 c), encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 8 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_249 c) (b2v_249_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 5 (by decide))), (pack17_packedBound (b2v_236 c) (b2v_236_canon c)), rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_236 c) (b2v_236_canon c)), (unpack17_pack17 (b2v_249 c) (b2v_249_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 5 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_250 c))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 1603
      { ops := m2v2B2FnOps_71, ip := 2495, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_236 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 20 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2590, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 24 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (251 + (319 + (198 + (230 + (164 + 441))))) = 1603 by decide)
  apply runsTo_trans (b2Fn71_phaseC4_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC4_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC4_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC4_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC4_c4 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC4_c5 c hcfg htbl hact tt rest alt)

private theorem b2l_phaseC5_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 61))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 61) (c.gc_canon 61 (by decide)))
private theorem b2l_phaseC5_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 61))) := sc_packedBound_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC5_hfmuM_0 c)
private theorem b2l_phaseC5_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 61))) = EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (c.gc 61)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC5_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 61) (c.gc_canon 61 (by decide))), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (c.gc 61) (c.gc_canon 61 (by decide)))]
private theorem b2l_phaseC5_hmuPb_3 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_142 c))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_142 c) (b2v_142_canon c))
private theorem b2l_phaseC5_hmuU_4 (c : B2Ctx) : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_142 c))) = EF3.mul (b2v_28 c) (b2v_142 c) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_142 c) (b2v_142_canon c)), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_142 c) (b2v_142_canon c))]
private theorem b2l_phaseC5_hmuPb_7 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_143 c))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_143 c) (b2v_143_canon c))
private theorem b2l_phaseC5_hmuU_8 (c : B2Ctx) : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_143 c))) = EF3.mul (b2v_28 c) (b2v_143 c) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_143 c) (b2v_143_canon c)), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_143 c) (b2v_143_canon c))]
private theorem b2l_phaseC5_hmuPb_9 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_140 c) (b2v_140_canon c))
private theorem b2l_phaseC5_hmuU_10 (c : B2Ctx) : unpack17 (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c))) = EF3.mul (b2v_28 c) (b2v_140 c) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_140 c) (b2v_140_canon c)), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_140 c) (b2v_140_canon c))]
private theorem b2Fn71_phaseC5_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 251
      { ops := m2v2B2FnOps_71, ip := 2590, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 24 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2608, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 24 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + 0)))))))))))))))))) = 251 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[69]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 69)) (b2_enc_u8_n 69 69 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 31 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 32 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 69, 1, 1, pack17 (b2v_162 c), pack17 (c.gc 61), pack17 (b2v_34 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 69 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 61) (c.gc_canon 61 (by decide))), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_34 c) (b2v_34_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC5_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[64, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 576)) (b2_enc_u16_n 64 2 576 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 34 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 35 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 576, b2v_14 c, (pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (c.gc 61)), _, (by rw [c.hColLo]; decide), fitsNum_small 576 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC5_hfmuA_1 c), by rw [b2_colLo_slice c 24 (by decide)]; exact (c.gc_canon 24 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC5_hfmuU_2 c), b2_colLo_slice c 24 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_251 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[23]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 23)) (b2_enc_u8_n 23 23 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 37 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 38 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 23, encodeScriptNum (pack17 (b2v_161 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 23 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[88, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c64 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 600)) (b2_enc_u16_n 88 2 600 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 0 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 1 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 600, b2v_14 c, pack17 (b2v_161 c), _, (by rw [c.hColLo]; decide), fitsNum_small 600 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_161 c) (b2v_161_canon c)), by rw [b2_colLo_slice c 25 (by decide)]; exact (c.gc_canon 25 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_161 c) (b2v_161_canon c)), b2_colLo_slice c 25 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_252 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 3 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 4 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 24, encodeScriptNum (pack17 (b2v_161 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 24 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[112, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 624)) (b2_enc_u16_n 112 2 624 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 6 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 7 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 624, b2v_14 c, pack17 (b2v_161 c), _, (by rw [c.hColLo]; decide), fitsNum_small 624 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_161 c) (b2v_161_canon c)), by rw [b2_colLo_slice c 26 (by decide)]; exact (c.gc_canon 26 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_161 c) (b2v_161_canon c)), b2_colLo_slice c 26 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_253 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC5_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 319
      { ops := m2v2B2FnOps_71, ip := 2608, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 24 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2626, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 25 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_6 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_6
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_56 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_56
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 160) + (1 + (1 + (1 + 0)))))))))))))))))) = 319 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[20]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 20)) (b2_enc_u8_n 20 20 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 9 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 10 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 20, encodeScriptNum (pack17 (b2v_171 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 20 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[136, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 648)) (b2_enc_u16_n 136 2 648 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 12 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 13 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 648, b2v_14 c, pack17 (b2v_171 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 648 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_171 c) (b2v_171_canon c)), by rw [b2_colLo_slice c 27 (by decide)]; exact (c.gc_canon 27 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_171 c) (b2v_171_canon c)), b2_colLo_slice c 27 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_254 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[136, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 648)) (b2_enc_u16_n 136 2 648 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 15 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn6_SLICE_PICK9E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 16 (by decide))) hlk_b2_6 decode_m2v2B2FnBody_6 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colHi, 648, _, (by rw [c.hColLo]; decide), fitsNum_small 648 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 27 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[56, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 17 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 312)) (b2_enc_u16_n 56 1 312 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 18 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 19 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 312, _, (by rw [c.hColHi]; decide), fitsNum_small 312 (by decide), rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 13 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[176, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 20 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 432)) (b2_enc_u16_n 176 1 432 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[84]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 21 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 24 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 22 (by decide))) hlk_b2_56 decode_m2v2B2FnBody_56 ⟨hcfg, htbl, rfl, rfl, c.colHi, 432, b2v_172 c, c.gc 27, c.gc 45, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 24 EF3.zero, tt.hd 24, tt.tail 25, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 432 (by decide), (b2v_172_canon c), (c.gc_canon 27 (by decide)), (c.gc_canon 45 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 24 (by decide)), by rw [b2_colHi_slice c 18 (by decide)]; exact (c.gc_canon 50 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 18 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_255 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[49]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 49)) (b2_enc_u8_n 49 49 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 24 (by decide))) (fitsNum_small 49 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 25 (by decide)))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC5_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 68
      { ops := m2v2B2FnOps_71, ip := 2626, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 25 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2644, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_256 c)) :: encodeScriptNum (pack17 (b2v_138 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 25 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_03 := m2v2B2_lk_fn49 htbl
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 39) + 0)))))))))))))))))) = 68 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 27 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[44]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 44)) (b2_enc_u8_n 44 44 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 29 (by decide))) (fitsNum_small 44 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 111)) (b2_enc_u8_n 111 111 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 31 (by decide))) (fitsNum_small 111 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 32 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 33 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 34 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 35 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_142 c) (b2v_142_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[113]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 113)) (b2_enc_u8_n 113 113 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 37 (by decide))) (fitsNum_small 113 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 38 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c65 39 (by decide))) (fitsNum_small 48 (by decide)) rfl
  apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 0 (by decide)))
  have haddk_5 := b2_packedBound_add_nat 9 (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 1 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_137 c) (b2v_137_canon c))) (fitsNum_small 9 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) haddk_5.1)
  have huaddk_6 : unpack17 ((pack17 (b2v_137 c)) + Int.ofNat 9) = EF3.add (b2v_137 c) ⟨Int.ofNat 9, 0, 0⟩ := by rw [haddk_5.2 (by unfold PNat; decide), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 2 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 3 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 2, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), (pack17 (b2v_137 c)) + Int.ofNat 9, m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_142 c)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (sc_packedBound_mono (by unfold PNat; decide) haddk_5.1), (b2l_phaseC5_hmuPb_3 c), rfl, rfl⟩
  rw [(b2l_phaseC5_hmuU_4 c), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), huaddk_6]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_256 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC5_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 188
      { ops := m2v2B2FnOps_71, ip := 2644, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_256 c)) :: encodeScriptNum (pack17 (b2v_138 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 25 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2662, codeSep := cs,
        stack := ByteArray.mk #[59] :: encodeScriptNum (Int.ofNat 49) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)) :: encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_143 c))) :: encodeScriptNum (pack17 (b2v_138 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_258 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 26 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_03 := m2v2B2_lk_fn49 htbl
  have hlk_b2_17 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_17
  have hlk_b2_70 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_70
  apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 96) + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + 0)))))))))))))))))) = 188 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 87)) (b2_enc_u8_n 87 87 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 5 (by decide))) (fitsNum_small 87 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[83]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 6 (by decide))) (by decide) (by decide)
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn70_ENC5_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 7 (by decide))) hlk_b2_70 decode_m2v2B2FnBody_70 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_138 c, b2v_256 c, c.gc 56, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_138_canon c), (b2v_256_canon c), (c.gc_canon 56 (by decide)), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_257 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[116]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 8 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 25 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn17_POP_PICK5_70_3_2E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 9 (by decide))) hlk_b2_17 decode_m2v2B2FnBody_17 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_257 c, (b2TTblList c).getD 25 EF3.zero, tt.hd 25, tt.tail 26, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_136 c)), _, _, (b2v_15_canon c), (b2v_257_canon c), (tt.hEnt 25 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_8 (y := encodeScriptNum (pack17 (b2v_258 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 10 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 11 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 12 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 112)) (b2_enc_u8_n 112 112 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 13 (by decide))) (fitsNum_small 112 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 15 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 16 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 17 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_143 c) (b2v_143_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[114]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 114)) (b2_enc_u8_n 114 114 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 19 (by decide))) (fitsNum_small 114 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[49]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 20 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 49)) (b2_enc_u8_n 49 49 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[59]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 21 (by decide))) (by decide) (by decide)
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC5_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 260
      { ops := m2v2B2FnOps_71, ip := 2662, codeSep := cs,
        stack := ByteArray.mk #[59] :: encodeScriptNum (Int.ofNat 49) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)) :: encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_143 c))) :: encodeScriptNum (pack17 (b2v_138 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_258 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 26 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2680, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 93) :: encodeScriptNum (pack17 (b2v_261 c)) :: encodeScriptNum (pack17 (b2v_139 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_260 c)) :: encodeScriptNum (pack17 (b2v_258 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 27 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_03 := m2v2B2_lk_fn49 htbl
  have hlk_b2_18 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  have hlk_b2_25 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_25
  have hlk_b2_29 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_29
  apply rt_cast_cost (show ((1 + 42) + (1 + (1 + ((1 + 162) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + 0)))))))))))))))))) = 260 by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 22 (by decide))) hlk_b2_18 decode_m2v2B2FnBody_18 ⟨hcfg, htbl, rfl, rfl, rfl, 49, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), pack17 (b2v_137 c), m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_143 c)), _, fitsNum_small 49 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_137 c) (b2v_137_canon c)), (b2l_phaseC5_hmuPb_7 c), rfl, rfl, rfl⟩
  rw [(b2l_phaseC5_hmuU_8 c), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (unpack17_pack17 (b2v_137 c) (b2v_137_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_259 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[99]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 99)) (b2_enc_u8_n 99 99 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[114]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 24 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 26 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn29_PICK_ENC5_POP_71_3_2F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 25 (by decide))) hlk_b2_29 decode_m2v2B2FnBody_29 ⟨hcfg, htbl, rfl, rfl, 99, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_138 c, b2v_259 c, b2v_42 c, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, b2v_15 c, (b2TTblList c).getD 26 EF3.zero, tt.hd 26, tt.tail 27, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_136 c)), _, _, fitsNum_small 99 (by decide), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_138_canon c), (b2v_259_canon c), (b2v_42_canon c), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2v_15_canon c), (tt.hEnt 26 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_8 (y := encodeScriptNum (pack17 (b2v_260 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 27 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[113]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 113)) (b2_enc_u8_n 113 113 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 29 (by decide))) (fitsNum_small 113 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[46]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 46)) (b2_enc_u8_n 46 46 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 31 (by decide))) (fitsNum_small 46 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 32 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 33 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_140 c) (b2v_140_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[115]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 34 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 115)) (b2_enc_u8_n 115 115 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 35 (by decide))) (fitsNum_small 115 (by decide)) rfl
  apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 36 (by decide)))
  apply rt_smallInt 14 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 37 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[14]) (m2v2_enc_small 14 (by decide) (by decide))
  have hl25_11 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 4) (by unfold PNat; decide) (pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide)))
  have ha25_12 : PackedBound ((15 * (1 * 1) * PNat ^ 2) + (PNat) * 2 ^ 4) ((m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c))) + (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)) * Int.ofNat (2 ^ 4)) := sc_packedBound_add (b2l_phaseC5_hmuPb_9 c) hl25_11.1
  apply rt_invoke cert_m2v2_b2Fn25_LSH_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 38 (by decide))) hlk_b2_25 decode_m2v2B2FnBody_25 ⟨hcfg, htbl, rfl, rfl, rfl, 4, pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero), m2v2MulUnredPk (pack17 (b2v_28 c)) (pack17 (b2v_140 c)), _, by decide, fitsNum_small 4 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide)))), (packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC5_hmuPb_9 c)), packedBound_fitsNum (by unfold PNat; decide) hl25_11.1, sc_packedBound_mono (by unfold PNat; decide) ha25_12, rfl, rfl⟩
  rw [sc_unpack17_add (b2l_phaseC5_hmuPb_9 c) hl25_11.1 (by unfold PNat; decide), (b2l_phaseC5_hmuU_10 c), hl25_11.2, (unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_261 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c66 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 93)) (b2_enc_u8_n 93 93 rfl (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC5_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 489
      { ops := m2v2B2FnOps_71, ip := 2680, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 93) :: encodeScriptNum (pack17 (b2v_261 c)) :: encodeScriptNum (pack17 (b2v_139 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_260 c)) :: encodeScriptNum (pack17 (b2v_258 c)) :: encodeScriptNum (pack17 (b2v_255 c)) :: encodeScriptNum (pack17 (b2v_254 c)) :: encodeScriptNum (pack17 (b2v_253 c)) :: encodeScriptNum (pack17 (b2v_252 c)) :: encodeScriptNum (pack17 (b2v_251 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 27 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2685, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_263 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 28 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_44 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_44
  have hlk_b2_70 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_70
  apply rt_cast_cost (show (1 + (1 + ((1 + 96) + (1 + ((1 + 388) + 0))))) = 489 by decide)
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 0 (by decide))) (fitsNum_small 93 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[83]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 1 (by decide))) (by decide) (by decide)
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn70_ENC5_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 2 (by decide))) hlk_b2_70 decode_m2v2B2FnBody_70 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_139 c, b2v_261 c, b2v_49 c, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_139_canon c), (b2v_261_canon c), (b2v_49_canon c), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_262 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[102]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 3 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 27 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn44_LOGUP_GROUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 4 (by decide))) hlk_b2_44 decode_m2v2B2FnBody_44 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_262 c, (b2TTblList c).getD 27 EF3.zero, b2v_251 c, b2v_252 c, b2v_253 c, b2v_254 c, b2v_255 c, b2v_258 c, b2v_260 c, c.lam, tt.hd 27, tt.tail 28, _, _, (b2v_15_canon c), (b2v_262_canon c), (tt.hEnt 27 (by decide)), (b2v_251_canon c), (b2v_252_canon c), (b2v_253_canon c), (b2v_254_canon c), (b2v_255_canon c), (b2v_258_canon c), (b2v_260_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_263 c))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 1575
      { ops := m2v2B2FnOps_71, ip := 2590, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_162 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 24 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2685, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_263 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 28 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (251 + (319 + (68 + (188 + (260 + 489))))) = 1575 by decide)
  apply runsTo_trans (b2Fn71_phaseC5_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC5_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC5_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC5_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC5_c4 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC5_c5 c hcfg htbl hact tt rest alt)

private theorem b2l_phaseC6_hfmuM_0 (c : B2Ctx) : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (b2v_179 c))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_179 c) (b2v_179_canon c))
private theorem b2l_phaseC6_hfmuA_1 (c : B2Ctx) : PackedBound ((PNat) + 15 * (1 * 1) * PNat ^ 2) ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (b2v_179 c))) := sc_packedBound_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC6_hfmuM_0 c)
private theorem b2l_phaseC6_hfmuU_2 (c : B2Ctx) : unpack17 ((pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (b2v_179 c))) = EF3.add (b2v_34 c) (EF3.mul (b2v_162 c) (b2v_179 c)) := by rw [sc_unpack17_add (pack17_packedBound (b2v_34 c) (b2v_34_canon c)) (b2l_phaseC6_hfmuM_0 c) (by unfold PNat; decide), (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_179 c) (b2v_179_canon c)), (unpack17_pack17 (b2v_162 c) (b2v_162_canon c)), (unpack17_pack17 (b2v_179 c) (b2v_179_canon c))]
private theorem b2Fn71_phaseC6_c0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 231
      { ops := m2v2B2FnOps_71, ip := 2685, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_263 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 28 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2703, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_168 c)) :: encodeScriptNum (pack17 (b2v_266 c)) :: encodeScriptNum (pack17 (b2v_265 c)) :: encodeScriptNum (pack17 (b2v_264 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 28 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_28 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_28
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_41
  have hlk_b2_42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_42
  have hlk_b2_51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_51
  apply rt_cast_cost (show (1 + (1 + ((1 + 48) + (1 + (1 + ((1 + 19) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + 0)))))))))))))))))) = 231 by decide)
  apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 5 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 6 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn28_PICK_FMA_PICK5B_16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 7 (by decide))) hlk_b2_28 decode_m2v2B2FnBody_28 ⟨hcfg, htbl, rfl, rfl, rfl, 9, 1, 1, PNat, pack17 (b2v_263 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero), pack17 (b2v_250 c), encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_162 c)), _, fitsNum_small 9 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_263 c) (b2v_263_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 6 (by decide))), (pack17_packedBound (b2v_250 c) (b2v_250_canon c)), rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_250 c) (b2v_250_canon c)), (unpack17_pack17 (b2v_263 c) (b2v_263_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 6 (by decide)))]
  apply b2_fold_2 (y := encodeScriptNum (pack17 (b2v_264 c))) rfl
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 8 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 9 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 10 (by decide))) hlk_b2_51 decode_m2v2B2FnBody_51 ⟨hcfg, htbl, rfl, rfl, rfl, 12, 1, 1, pack17 (b2v_162 c), pack17 (b2v_179 c), pack17 (b2v_34 c), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 12 (by decide), by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_162 c) (b2v_162_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_179 c) (b2v_179_canon c)), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_34 c) (b2v_34_canon c))), packedBound_fitsNum (by unfold PNat; decide) (b2l_phaseC6_hfmuA_1 c), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[160, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 672)) (b2_enc_u16_n 160 2 672 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 12 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 13 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, (PNat) + 15 * (1 * 1) * PNat ^ 2, c.colLo, 672, b2v_14 c, (pack17 (b2v_34 c)) + m2v2MulUnredPk (pack17 (b2v_162 c)) (pack17 (b2v_179 c)), _, (by rw [c.hColLo]; decide), fitsNum_small 672 (by decide), by unfold PNat; decide, (b2v_14_canon c), (b2l_phaseC6_hfmuA_1 c), by rw [b2_colLo_slice c 28 (by decide)]; exact (c.gc_canon 28 (by decide)), rfl, rfl⟩
  rw [(b2l_phaseC6_hfmuU_2 c), b2_colLo_slice c 28 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_265 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[19]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 19)) (b2_enc_u8_n 19 19 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 15 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn42_PICK3_6D_97 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 16 (by decide))) hlk_b2_42 decode_m2v2B2FnBody_42 ⟨hcfg, rfl, rfl, rfl, 19, encodeScriptNum (pack17 (b2v_168 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 19 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[184, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 17 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 696)) (b2_enc_u16_n 184 2 696 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 18 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 19 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 696, b2v_14 c, pack17 (b2v_168 c), _, (by rw [c.hColLo]; decide), fitsNum_small 696 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_168 c) (b2v_168_canon c)), by rw [b2_colLo_slice c 29 (by decide)]; exact (c.gc_canon 29 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_168 c) (b2v_168_canon c)), b2_colLo_slice c 29 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_266 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[20]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 20 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 20)) (b2_enc_u8_n 20 20 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 21 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn41_PICK3_6E_98 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 22 (by decide))) hlk_b2_41 decode_m2v2B2FnBody_41 ⟨hcfg, rfl, rfl, rfl, 20, encodeScriptNum (pack17 (b2v_168 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 20 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC6_c1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 387
      { ops := m2v2B2FnOps_71, ip := 2703, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_168 c)) :: encodeScriptNum (pack17 (b2v_266 c)) :: encodeScriptNum (pack17 (b2v_265 c)) :: encodeScriptNum (pack17 (b2v_264 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 28 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2721, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_269 c)) :: encodeScriptNum (pack17 (b2v_268 c)) :: encodeScriptNum (pack17 (b2v_267 c)) :: encodeScriptNum (pack17 (b2v_266 c)) :: encodeScriptNum (pack17 (b2v_265 c)) :: encodeScriptNum (pack17 (b2v_264 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 29 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_6 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_6
  have hlk_b2_36 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_36
  have hlk_b2_39 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  have hlk_b2_40 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_40
  have hlk_b2_56 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_56
  have hlk_b2_57 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_57
  apply rt_cast_cost (show (1 + (1 + ((1 + 68) + (1 + (1 + ((1 + 5) + (1 + (1 + ((1 + 84) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 160) + 0)))))))))))))))))) = 387 by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[208, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 720)) (b2_enc_u16_n 208 2 720 rfl (by decide) (by decide))
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 24 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[10]) (m2v2_enc_small 10 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 25 (by decide))) hlk_b2_39 decode_m2v2B2FnBody_39 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 720, b2v_14 c, pack17 (b2v_168 c), _, (by rw [c.hColLo]; decide), fitsNum_small 720 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_168 c) (b2v_168_canon c)), by rw [b2_colLo_slice c 30 (by decide)]; exact (c.gc_canon 30 (by decide)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_168 c) (b2v_168_canon c)), b2_colLo_slice c 30 (by decide)]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_267 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[21]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 21)) (b2_enc_u8_n 21 21 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 27 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn40_PICK3_6F_99 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 28 (by decide))) hlk_b2_40 decode_m2v2B2FnBody_40 ⟨hcfg, rfl, rfl, rfl, 21, encodeScriptNum (pack17 (b2v_168 c)), encodeScriptNum (pack17 (b2v_14 c)), c.colLo, _, fitsNum_small 21 (by decide), rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[232, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 29 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 744)) (b2_enc_u16_n 232 2 744 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 30 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 31 (by decide))) hlk_b2_57 decode_m2v2B2FnBody_57 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, c.colLo, 744, b2v_14 c, pack17 (b2v_168 c), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_172 c)), c.colLo, _, (by rw [c.hColLo]; decide), fitsNum_small 744 (by decide), by unfold PNat; decide, (b2v_14_canon c), (pack17_packedBound (b2v_168 c) (b2v_168_canon c)), by rw [b2_colLo_slice c 31 (by decide)]; exact (c.gc_canon 31 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_168 c) (b2v_168_canon c)), b2_colLo_slice c 31 (by decide)]
  apply b2_fold_7 (y := encodeScriptNum (pack17 (b2v_268 c))) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[160, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 32 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 672)) (b2_enc_u16_n 160 2 672 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[110]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 33 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn6_SLICE_PICK9E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 34 (by decide))) hlk_b2_6 decode_m2v2B2FnBody_6 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colHi, 672, _, (by rw [c.hColLo]; decide), fitsNum_small 672 (by decide), rfl, rfl, rfl⟩
  rw [b2_colLo_slice c 28 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[80, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 336)) (b2_enc_u16_n 80 1 336 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 36 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn36_SLICE_PICK9F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 37 (by decide))) hlk_b2_36 decode_m2v2B2FnBody_36 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 336, _, (by rw [c.hColHi]; decide), fitsNum_small 336 (by decide), rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 14 (by decide)]
  apply rt_push (.direct 2) (ByteArray.mk #[200, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 38 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 456)) (b2_enc_u16_n 200 1 456 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[84]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c67 39 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 28 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 0 (by decide))) hlk_b2_56 decode_m2v2B2FnBody_56 ⟨hcfg, htbl, rfl, rfl, c.colHi, 456, b2v_172 c, c.gc 28, c.gc 46, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_15 c, (b2TTblList c).getD 28 EF3.zero, tt.hd 28, tt.tail 29, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), _, _, (by rw [c.hColHi]; decide), fitsNum_small 456 (by decide), (b2v_172_canon c), (c.gc_canon 28 (by decide)), (c.gc_canon 46 (by decide)), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_15_canon c), (tt.hEnt 28 (by decide)), by rw [b2_colHi_slice c 19 (by decide)]; exact (c.gc_canon 51 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [b2_colHi_slice c 19 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 (b2v_269 c))) rfl
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC6_c2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 177
      { ops := m2v2B2FnOps_71, ip := 2721, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_269 c)) :: encodeScriptNum (pack17 (b2v_268 c)) :: encodeScriptNum (pack17 (b2v_267 c)) :: encodeScriptNum (pack17 (b2v_266 c)) :: encodeScriptNum (pack17 (b2v_265 c)) :: encodeScriptNum (pack17 (b2v_264 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 29 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2739, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 42) :: encodeScriptNum (pack17 (b2v_139 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_271 c)) :: encodeScriptNum (pack17 (b2v_269 c)) :: encodeScriptNum (pack17 (b2v_268 c)) :: encodeScriptNum (pack17 (b2v_267 c)) :: encodeScriptNum (pack17 (b2v_266 c)) :: encodeScriptNum (pack17 (b2v_265 c)) :: encodeScriptNum (pack17 (b2v_264 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 30 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_17 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_17
  have hlk_b2_70 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_70
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 96) + (1 + ((1 + 63) + (1 + (1 + (1 + 0)))))))))))))))))) = 177 by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[49]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 1 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 49)) (b2_enc_u8_n 49 49 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 2 (by decide))) (fitsNum_small 49 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 3 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 5 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[43]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 43)) (b2_enc_u8_n 43 43 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 7 (by decide))) (fitsNum_small 43 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 8 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 9 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 10 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 75)) (b2_enc_u8_n 75 75 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 11 (by decide))) (fitsNum_small 75 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[83]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 12 (by decide))) (by decide) (by decide)
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn70_ENC5_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 13 (by decide))) hlk_b2_70 decode_m2v2B2FnBody_70 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_139 c, b2v_141 c, b2v_57 c, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_139_canon c), (b2v_141_canon c), (b2v_57_canon c), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_270 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[116]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 14 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 29 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn17_POP_PICK5_70_3_2E hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 15 (by decide))) hlk_b2_17 decode_m2v2B2FnBody_17 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_270 c, (b2TTblList c).getD 29 EF3.zero, tt.hd 29, tt.tail 30, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_136 c)), _, _, (b2v_15_canon c), (b2v_270_canon c), (tt.hEnt 29 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_8 (y := encodeScriptNum (pack17 (b2v_271 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[44]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 44)) (b2_enc_u8_n 44 44 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 17 (by decide))) (fitsNum_small 44 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC6_c3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 706
      { ops := m2v2B2FnOps_71, ip := 2739, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 42) :: encodeScriptNum (pack17 (b2v_139 c)) :: encodeScriptNum (pack17 (b2v_136 c)) :: encodeScriptNum 3 :: encodeScriptNum (pack17 (b2v_112 c)) :: encodeScriptNum (pack17 (b2v_111 c)) :: encodeScriptNum (pack17 (b2v_110 c)) :: encodeScriptNum (pack17 (c.beta)) :: encodeScriptNum (pack17 (c.gamma)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_271 c)) :: encodeScriptNum (pack17 (b2v_269 c)) :: encodeScriptNum (pack17 (b2v_268 c)) :: encodeScriptNum (pack17 (b2v_267 c)) :: encodeScriptNum (pack17 (b2v_266 c)) :: encodeScriptNum (pack17 (b2v_265 c)) :: encodeScriptNum (pack17 (b2v_264 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 30 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2757, codeSep := cs,
        stack := tt.tail 32 :: encodeScriptNum (pack17 (b2v_275 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b2_18 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  have hlk_b2_29 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_29
  have hlk_b2_44 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_44
  have hlk_b2_70 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_70
  apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 162) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 96) + (1 + ((1 + 388) + (1 + (1 + ((1 + 42) + (1 + 0)))))))))))))))))) = 706 by decide)
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 19 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[91]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 20 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 91)) (b2_enc_u8_n 91 91 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[114]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 21 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 30 (by decide)]
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn29_PICK_ENC5_POP_71_3_2F hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 22 (by decide))) hlk_b2_29 decode_m2v2B2FnBody_29 ⟨hcfg, htbl, rfl, rfl, 91, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_139 c, b2v_142 c, b2v_50 c, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, b2v_15 c, (b2TTblList c).getD 30 EF3.zero, tt.hd 30, tt.tail 31, encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_136 c)), _, _, fitsNum_small 91 (by decide), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_139_canon c), (b2v_142_canon c), (b2v_50_canon c), c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2v_15_canon c), (tt.hEnt 30 (by decide)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_8 (y := encodeScriptNum (pack17 (b2v_272 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 24 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 26 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 27 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 78)) (b2_enc_u8_n 78 78 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 28 (by decide))) (fitsNum_small 78 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[83]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 29 (by decide))) (by decide) (by decide)
  apply b2_fold_5 (y := encodeScriptNum (pack17 ⟨Int.ofNat 3, 0, 0⟩)) (b2_enc_pack17_nat 3 (by unfold PNat; decide))
  apply rt_invoke cert_m2v2_b2Fn70_ENC5_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 30 (by decide))) hlk_b2_70 decode_m2v2B2FnBody_70 ⟨hcfg, htbl, rfl, rfl, rfl, c.gamma, c.beta, b2v_110 c, b2v_111 c, b2v_112 c, ⟨Int.ofNat 3, 0, 0⟩, b2v_136 c, b2v_139 c, b2v_143 c, b2v_56 c, _, c.gamma_canon, c.beta_canon, (b2v_110_canon c), (b2v_111_canon c), (b2v_112_canon c), (b2_ef3_nat_canon 3 (by unfold PNat; decide)), (b2v_136_canon c), (b2v_139_canon c), (b2v_143_canon c), (b2v_56_canon c), rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_273 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[102]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 31 (by decide))) (by decide) (by decide)
  rw [tt.hSplit 31 (by decide)]
  apply rt_invoke cert_m2v2_b2Fn44_LOGUP_GROUP_FINISH hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 32 (by decide))) hlk_b2_44 decode_m2v2B2FnBody_44 ⟨hcfg, htbl, rfl, rfl, b2v_15 c, b2v_273 c, (b2TTblList c).getD 31 EF3.zero, b2v_265 c, b2v_266 c, b2v_267 c, b2v_268 c, b2v_269 c, b2v_271 c, b2v_272 c, c.lam, tt.hd 31, tt.tail 32, _, _, (b2v_15_canon c), (b2v_273_canon c), (tt.hEnt 31 (by decide)), (b2v_265_canon c), (b2v_266_canon c), (b2v_267_canon c), (b2v_268_canon c), (b2v_269_canon c), (b2v_271_canon c), (b2v_272_canon c), c.lam_canon, rfl, rfl, rfl, rfl, rfl⟩
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_274 c))) rfl
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 33 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[59]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 34 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 35 (by decide))) hlk_b2_18 decode_m2v2B2FnBody_18 ⟨hcfg, htbl, rfl, rfl, rfl, 10, 1, 1, PNat, pack17 (b2v_274 c), pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero), pack17 (b2v_264 c), _, fitsNum_small 10 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_274 c) (b2v_274_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 7 (by decide))), (pack17_packedBound (b2v_264 c) (b2v_264_canon c)), rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_264 c) (b2v_264_canon c)), (unpack17_pack17 (b2v_274 c) (b2v_274_canon c)), (unpack17_pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.grg_canon 0 (by decide)) (c.grg_canon 1 (by decide)) (c.grg_canon 2 (by decide)) 7 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_275 c))) rfl
  apply rt_fromAlt hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 36 (by decide)))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC6_c4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 117
      { ops := m2v2B2FnOps_71, ip := 2757, codeSep := cs,
        stack := tt.tail 32 :: encodeScriptNum (pack17 (b2v_275 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2775, codeSep := cs,
        stack := encodeEF3_24 (b2v_109 c) :: encodeEF3_24 (b2v_275 c) :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_05 := m2v2B2_lk_fn51 htbl
  have hlk_b2_48 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_48
  apply rt_cast_cost (show (1 + (1 + ((1 + 21) + (1 + (1 + ((1 + 13) + (1 + ((1 + 13) + (1 + ((1 + 13) + (1 + ((1 + 13) + (1 + ((1 + 13) + (1 + ((1 + 13) + (1 + (1 + 0)))))))))))))))))) = 117 by decide)
  apply rt_drop hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 37 (by decide)))
  apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 38 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[5]) (m2v2_enc_small 5 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c68 39 (by decide))) hlk_b1_05 decode_m2v2FnBody_51 ⟨hcfg, rfl, rfl, rfl, b2v_275 c, _, (b2v_275_canon c), rfl, rfl⟩
  apply rt_toAlt hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 0 (by decide)))
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 1 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn48_DROP26 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 2 (by decide))) hlk_b2_48 decode_m2v2B2FnBody_48 ⟨hcfg, rfl, rfl, rfl, [encodeScriptNum (pack17 (c.lam)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)), encodeScriptNum (pack17 (b2v_179 c)), encodeScriptNum (pack17 (b2v_178 c)), encodeScriptNum (pack17 (b2v_177 c)), encodeScriptNum (pack17 (b2v_176 c)), encodeScriptNum (pack17 (b2v_174 c)), encodeScriptNum (pack17 (b2v_173 c)), encodeScriptNum (pack17 (b2v_172 c)), encodeScriptNum (pack17 (b2v_171 c)), encodeScriptNum (pack17 (b2v_168 c)), encodeScriptNum (pack17 (b2v_167 c)), encodeScriptNum (pack17 (b2v_164 c)), encodeScriptNum (pack17 (b2v_162 c)), encodeScriptNum (pack17 (b2v_161 c)), encodeScriptNum (pack17 (b2v_160 c)), encodeScriptNum (pack17 (b2v_159 c)), encodeScriptNum (pack17 (b2v_151 c)), encodeScriptNum (pack17 (b2v_143 c))], _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 3 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn48_DROP26 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 4 (by decide))) hlk_b2_48 decode_m2v2B2FnBody_48 ⟨hcfg, rfl, rfl, rfl, [encodeScriptNum (pack17 (b2v_142 c)), encodeScriptNum (pack17 (b2v_141 c)), encodeScriptNum (pack17 (b2v_140 c)), encodeScriptNum (pack17 (b2v_139 c)), encodeScriptNum (pack17 (b2v_138 c)), encodeScriptNum (pack17 (b2v_137 c)), encodeScriptNum (pack17 (b2v_136 c)), encodeScriptNum (pack17 (b2v_126 c)), encodeScriptNum (pack17 (b2v_125 c)), encodeScriptNum (pack17 (b2v_119 c)), encodeScriptNum (pack17 (b2v_114 c)), encodeScriptNum (pack17 (b2v_113 c)), encodeScriptNum (pack17 (b2v_112 c)), encodeScriptNum (pack17 (b2v_111 c)), encodeScriptNum (pack17 (b2v_110 c)), encodeScriptNum (pack17 (c.beta)), encodeScriptNum (pack17 (c.gamma)), encodeScriptNum (pack17 (c.alphaAir)), encodeScriptNum (pack17 (b2v_70 c)), encodeScriptNum (pack17 (b2v_69 c)), encodeScriptNum (pack17 (b2v_68 c)), encodeScriptNum (pack17 (b2v_67 c)), encodeScriptNum (pack17 (b2v_66 c)), encodeScriptNum (pack17 (b2v_65 c)), encodeScriptNum (pack17 (b2v_64 c)), encodeScriptNum (pack17 (b2v_63 c))], _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 5 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn48_DROP26 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 6 (by decide))) hlk_b2_48 decode_m2v2B2FnBody_48 ⟨hcfg, rfl, rfl, rfl, [encodeScriptNum (pack17 (b2v_62 c)), encodeScriptNum (pack17 (c.gc 31)), encodeScriptNum (pack17 (c.gc 30)), encodeScriptNum (pack17 (b2v_61 c)), encodeScriptNum (pack17 (b2v_60 c)), encodeScriptNum (pack17 (b2v_59 c)), encodeScriptNum (pack17 (b2v_58 c)), encodeScriptNum (pack17 (b2v_57 c)), encodeScriptNum (pack17 (b2v_56 c)), encodeScriptNum (pack17 (b2v_55 c)), encodeScriptNum (pack17 (b2v_54 c)), encodeScriptNum (pack17 (b2v_52 c)), encodeScriptNum (pack17 (c.gc 63)), encodeScriptNum (pack17 (c.gc 62)), encodeScriptNum (pack17 (c.gc 61)), encodeScriptNum (pack17 (c.gc 60)), encodeScriptNum (pack17 (c.gc 59)), encodeScriptNum (pack17 (c.gc 58)), encodeScriptNum (pack17 (c.gc 57)), encodeScriptNum (pack17 (c.gc 56)), encodeScriptNum (pack17 (c.gc 55)), encodeScriptNum (pack17 (b2v_51 c)), encodeScriptNum (pack17 (b2v_50 c)), encodeScriptNum (pack17 (b2v_49 c)), encodeScriptNum (pack17 (b2v_48 c)), encodeScriptNum (pack17 (b2v_47 c))], _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 7 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn48_DROP26 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 8 (by decide))) hlk_b2_48 decode_m2v2B2FnBody_48 ⟨hcfg, rfl, rfl, rfl, [encodeScriptNum (pack17 (b2v_46 c)), encodeScriptNum (pack17 (b2v_45 c)), encodeScriptNum (pack17 (b2v_44 c)), encodeScriptNum (pack17 (b2v_43 c)), encodeScriptNum (pack17 (b2v_42 c)), encodeScriptNum (pack17 (b2v_41 c)), encodeScriptNum (pack17 (b2v_40 c)), encodeScriptNum (pack17 (b2v_39 c)), encodeScriptNum (pack17 (b2v_38 c)), encodeScriptNum (pack17 (b2v_37 c)), encodeScriptNum (pack17 (b2v_36 c)), encodeScriptNum (pack17 (b2v_35 c)), encodeScriptNum (pack17 (b2v_34 c)), encodeScriptNum (pack17 (b2v_33 c)), encodeScriptNum (pack17 (b2v_32 c)), encodeScriptNum (pack17 (b2v_31 c)), encodeScriptNum (pack17 (b2v_30 c)), encodeScriptNum (pack17 (b2v_29 c)), encodeScriptNum (pack17 (b2v_28 c)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)), encodeScriptNum (pack17 (b2v_27 c)), encodeScriptNum (pack17 (b2v_25 c)), encodeScriptNum (pack17 (b2v_24 c)), encodeScriptNum (pack17 (b2v_20 c)), encodeScriptNum (pack17 (b2v_19 c)), encodeScriptNum (pack17 (b2v_18 c))], _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 9 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn48_DROP26 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 10 (by decide))) hlk_b2_48 decode_m2v2B2FnBody_48 ⟨hcfg, rfl, rfl, rfl, [encodeScriptNum (pack17 (b2v_16 c)), encodeScriptNum (pack17 (b2v_15 c)), encodeScriptNum (pack17 (b2v_14 c)), encodeScriptNum (pack17 (b2v_13 c)), encodeScriptNum (pack17 (b2v_10 c)), encodeScriptNum (pack17 (b2v_9 c)), encodeScriptNum (pack17 (b2v_8 c)), encodeScriptNum (pack17 (b2v_7 c)), encodeScriptNum (pack17 (b2v_6 c)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 5 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 6 EF3.zero)), encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)), encodeScriptNum (pack17 (b2v_5 c))], _, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 11 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn48_DROP26 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 12 (by decide))) hlk_b2_48 decode_m2v2B2FnBody_48 ⟨hcfg, rfl, rfl, rfl, [encodeScriptNum (pack17 (b2v_4 c)), encodeScriptNum (pack17 (b2v_3 c)), encodeScriptNum (pack17 (b2v_2 c)), encodeScriptNum (pack17 (b2v_1 c)), encodeScriptNum (pack17 (b2v_0 c)), encodeScriptNum (pack17 (c.gx 10)), encodeScriptNum (pack17 (c.gx 9)), encodeScriptNum (pack17 (c.gx 8)), encodeScriptNum (pack17 (c.gx 7)), encodeScriptNum (pack17 (c.gx 6)), encodeScriptNum (pack17 (c.gx 5)), encodeScriptNum (pack17 (c.gx 4)), encodeScriptNum (pack17 (c.gx 3)), encodeScriptNum (pack17 (c.gx 2)), encodeScriptNum (pack17 (c.gx 1)), encodeScriptNum (pack17 (c.gx 0)), c.colHi, c.colLo, c.lamB, c.rGroupB, c.betaB, c.gammaB, c.alphaAirB, c.nfBytes, c.colBytes, c.rZc], _, rfl, rfl, rfl⟩
  apply rt_fromAlt hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 13 (by decide)))
  apply rt_fromAlt hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 14 (by decide)))
  exact b2_rt_refl (by omega)

private theorem b2Fn71_phaseC6_c5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (_hcfg : OkCfg cfg) (_htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (_tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 1
      { ops := m2v2B2FnOps_71, ip := 2775, codeSep := cs,
        stack := encodeEF3_24 (b2v_109 c) :: encodeEF3_24 (b2v_275 c) :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2776, codeSep := cs,
        stack := encodeEF3_24 (b2v_275 c) :: encodeEF3_24 (b2v_109 c) :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  apply rt_cast_cost (show (1 + 0) = 1 by decide)
  apply rt_swap hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c69 15 (by decide)))
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseC6 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c)
    (rest alt : List ByteArray) :
    RunsTo 1619
      { ops := m2v2B2FnOps_71, ip := 2685, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_263 c)) :: encodeScriptNum (pack17 (b2v_250 c)) :: encodeScriptNum (pack17 (c.lam)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)).getD 7 EF3.zero)) :: b2St_147 c rest,
        altStack := tt.tail 28 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2776, codeSep := cs,
        stack := encodeEF3_24 (b2v_275 c) :: encodeEF3_24 (b2v_109 c) :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (231 + (387 + (177 + (706 + (117 + 1))))) = 1619 by decide)
  apply runsTo_trans (b2Fn71_phaseC6_c0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC6_c1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC6_c2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC6_c3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC6_c4 c hcfg htbl hact tt rest alt)
  exact (b2Fn71_phaseC6_c5 c hcfg htbl hact tt rest alt)

theorem b2Fn71_mainC (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (tt : B2TTbl32 c) (rest alt : List ByteArray) :
    RunsTo 13943
      { ops := m2v2B2FnOps_71, ip := 2034, codeSep := cs,
        stack := b2St_147 c rest,
        altStack := tt.tail 0 :: encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 2776, codeSep := cs,
        stack := encodeEF3_24 (b2v_275 c) :: encodeEF3_24 (b2v_109 c) :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (2438 + (3120 + (1767 + (1821 + (1603 + (1575 + 1619)))))) = 13943 by decide)
  apply runsTo_trans (b2Fn71_phaseC0 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC1 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC2 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC3 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC4 c hcfg htbl hact tt rest alt)
  apply runsTo_trans (b2Fn71_phaseC5 c hcfg htbl hact tt rest alt)
  exact b2Fn71_phaseC6 c hcfg htbl hact tt rest alt

end CashVM.WhirM2Blake3V2Cert
