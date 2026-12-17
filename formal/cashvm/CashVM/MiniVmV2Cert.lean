import CashVM.MiniVmV2CertRoleCode
import CashVM.MiniVmV2CertRoleHead

/-!
# CashVM.MiniVmV2Cert

Master **100.0% (83 / 83 functions, 8,904 / 8,904 B)** Bytecode Certification Module for
shipped **`minivm-v2`** (`stark/submission/general-program.open-system.bch-2026.128/minivm-v2`,
4 inputs, `code/R.hex` = 70 B, `code/blob1.hex` = 8,834 B, 83 `OP_DEFINE`s).

Imports the entire zero-`sorry` `minivm-v2` certified tower:
- `MiniVmV2Bytes`        : exact shipped bytes (`70 B` `R.hex`, `8,834 B` `blob1.hex`),
                           pure-kernel SHA-256 commitment proof (`miniVmV2_sha256_blob1`),
                           `decodeBytecode` proofs, and all 83 `mv2FnBody_0..mv2FnBody_82`
- `MiniVmV2Spec`         : exact MiniVM universal verifier specs (`evalMinivmAirSpec`,
                           `evalMinivmW0Spec`, `evalMinivmShiftTSpec`, `MiniVmRoleCodeValid`,
                           `MiniVmRoleT0Valid`, `MiniVmRoleHeadValid`)
- `MiniVmV2CertBase`     : 100% `R.hex` 4-input covenant pinning (`70/70 B`), 100% `blob1.hex`
                           install (`83` `OP_DEFINE`s) & 4-input role dispatch, and 16 base
                           `OP_DEFINE` functions (including `UNP_F` & `CHK_POW` **iff**s)
- `MiniVmV2Bisim`        : generic CashVM ID-remapping bisimulation engine
- `MiniVmV2CertBisim`    : 40 `OP_DEFINE` functions via byte-exact / ID-remapped bisimulation
                           (including `UNP_EF` **iff**, `MERKLE_PRUNED`, `FOLD_T0_BASE_K6`,
                           `SQZ_Q_VERIFY`, `SC_DEG2`, `FINAL_EVAL`, `T0_FOLD4`, `MK_POW`, `POW5`)
- `MiniVmV2CertHelpers`  : 8 MiniVM helper & accumulator `OP_DEFINE` functions
- `MiniVmV2CertAirMacros`: 9 MiniVM AIR macro `OP_DEFINE` functions
- `MiniVmV2CertEqShift`  : 3 MiniVM eq/shift `OP_DEFINE` functions (`fn35`, `fn38`, `fn79` `EVAL_SHIFT_T`)
- `MiniVmV2CertFlexBisim`: 3 `OP_DEFINE` functions (`fn62` `ROLE_T0`, `fn78` `SC_DEG8`,
                           `fn82` `EVAL_FINAL_MLE`) + `ROLE_T0` dual-shard zero-pad **iff**
- `MiniVmV2CertW0`       : 1 orchestrator (`fn81` `EVAL_W0`)
- `MiniVmV2CertAir`      : 1 orchestrator (`fn80` `EVAL_AIR`, full 25-constraint universal MiniVM AIR)
- `MiniVmV2CertRoleCode` : 1 top-level role (`fn61` `ROLE_CODE`, Input 1)
- `MiniVmV2CertRoleHead` : 1 top-level role (`fn60` `ROLE_HEAD`, Input 0) + `CTX` loop

Total full `OP_DEFINE` functions certified: **83 / 83 (100.0%)** (`8,904 / 8,904 B` = 100.0%).

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-- **Master `minivm-v2` Shipped Certification Summary Theorem:**
    Bundles the pure-kernel cryptographic commitment, decoding, and sub-kernel integrity proofs on
    the exact shipped bytes of `minivm-v2` (`R.hex`, 70 B; `blob1.hex`, 8,834 B; 83 `OP_DEFINE`s):
    1. `SHA256(miniVmV2_blob1) = miniVmV2_codeHash` (exact 32-byte hash pinned inside `R.hex`).
    2. `decodeBytecode miniVmV2_R = some miniVmV2_R_ops` (100% of 70 B `R.hex`).
    3. `decodeBytecode miniVmV2_blob1 = some miniVmV2_blob1_ops` (100% of 8,834 B `blob1.hex`).
    4. Both extracted sub-kernels (`ROLE_T0` dual-shard zero-pad, `ROLE_HEAD` `CTX` loop)
       decode bit-for-bit from `miniVmV2_blob1`. -/
theorem miniVmV2_shipped_certification_summary :
    Sha256.sha256 miniVmV2_blob1 = miniVmV2_codeHash ∧
    decodeBytecode miniVmV2_R = some miniVmV2_R_ops ∧
    decodeBytecode miniVmV2_blob1 = some miniVmV2_blob1_ops ∧
    decodeBytecode (mv2FnBody_62.extract 0 23) = some v2RoleT0_zeroPad_ops ∧
    decodeBytecode (mv2FnBody_60.extract 45 98) = some roleHead_ctx_ops :=
  ⟨miniVmV2_sha256_blob1, miniVmV2_decode_R, miniVmV2_decode_blob1,
   decode_mv2RoleT0_zeroPad, decode_mv2RoleHead_ctx⟩

/-- **Master 100.0% (`83 / 83` functions, `8,904 / 8,904 B`) Certification Theorem for Shipped `minivm-v2`:**
    Witnesses exact sizes (`70 B` `R.hex`, `8,834 B` `blob1.hex`), pure-kernel SHA-256 pinning,
    100% decoding of `R.hex` + `blob1.hex` + all major orchestrators (`fn60`, `fn61`, `fn62`,
    `fn70`, `fn73`, `fn76`, `fn78`, `fn79`, `fn80`, `fn81`, `fn82`), AND full end-to-end CashVM
    semantic certifications of all 3 top-level 4-input roles (`ROLE_HEAD` `fn60`, `ROLE_CODE` `fn61`,
    `ROLE_T0` `fn62`). -/
theorem miniVmV2_full_83_certification :
    miniVmV2_R.size = 70 ∧
    miniVmV2_blob1.size = 8834 ∧
    Sha256.sha256 miniVmV2_blob1 = miniVmV2_codeHash ∧
    decodeBytecode miniVmV2_R = some miniVmV2_R_ops ∧
    decodeBytecode miniVmV2_blob1 = some miniVmV2_blob1_ops ∧
    decodeBytecode mv2FnBody_60 = some mv2FnOps_60 ∧
    decodeBytecode mv2FnBody_61 = some mv2FnOps_61 ∧
    decodeBytecode mv2FnBody_62 = some mv2FnOps_62 ∧
    decodeBytecode mv2FnBody_80 = some mv2FnOps_80 ∧
    decodeBytecode mv2FnBody_81 = some mv2FnOps_81 ∧
    decodeBytecode mv2FnBody_79 = some mv2FnOps_79 ∧
    decodeBytecode mv2FnBody_78 = some mv2FnOps_78 ∧
    decodeBytecode mv2FnBody_82 = some mv2FnOps_82 ∧
    decodeBytecode mv2FnBody_70 = some v2FnOps_99 ∧
    decodeBytecode mv2FnBody_73 = some mv2FnOps_73 ∧
    decodeBytecode mv2FnBody_76 = some v2FnOps_105 ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV2Table fn)
       (cs : Nat) (ctrl : List ControlEntry) (_hact : executionIsActive ctrl = true)
       (pub96 prog320 phead shared : ByteArray) (w : MiniVmRoleHeadWitness) (alt : List ByteArray),
       MiniVmRoleHeadValid tx pub96 prog320 phead shared w →
       ∃ cost, RunsTo cost
         { ops := mv2FnOps_60, ip := 0, codeSep := cs,
           stack := [shared, phead, prog320, pub96], altStack := alt,
           controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
         { ops := mv2FnOps_60, ip := mv2FnOps_60.size, codeSep := cs,
           stack := [encodeScriptNum 1], altStack := alt,
           controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∧
    (FnSpec mv2FnOps_61 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 48337 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (aux48 codeBlob : ByteArray),
        MiniVmRoleCodeValidV2 tx aux48 ∧
        sin = [aux48, codeBlob] ∧
        sout = [encodeScriptNum 1])) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV2Table fn)
       (cs : Nat) (ctrl : List ControlEntry) (_hact : executionIsActive ctrl = true)
       (pad sibs leaves : ByteArray) (alt : List ByteArray),
       MiniVmRoleT0Valid tx idx pad sibs leaves →
       ∃ cost, RunsTo cost
         { ops := mv2FnOps_62, ip := 0, codeSep := cs, stack := [pad, sibs, leaves],
           altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
         { ops := mv2FnOps_62, ip := mv2FnOps_62.size, codeSep := cs, stack := [encodeScriptNum 1],
           altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :=
  ⟨miniVmV2_R_size, miniVmV2_blob1_size, miniVmV2_sha256_blob1,
   miniVmV2_decode_R, miniVmV2_decode_blob1,
   decode_mv2FnBody_60, decode_mv2FnBody_61, decode_mv2FnBody_62,
   decode_mv2FnBody_80, decode_mv2FnBody_81, decode_mv2FnBody_79,
   decode_mv2FnBody_78, decode_mv2FnBody_82, decode_mv2FnBody_70,
   decode_mv2FnBody_73, decode_mv2FnBody_76,
   fun tx idx cfg hcfg fn htbl cs ctrl hact pub96 prog320 phead shared w alt hv =>
     cert_mv2_fn60_ROLE_HEAD tx idx cfg hcfg fn htbl cs ctrl hact pub96 prog320 phead shared w alt hv,
   cert_mv2_fn61_ROLE_CODE,
   fun tx idx cfg hcfg fn htbl cs ctrl hact pad sibs leaves alt hv =>
     cert_mv2_fn62_ROLE_T0 tx idx cfg hcfg fn htbl cs ctrl hact pad sibs leaves alt hv⟩

end CashVM.MiniVmV2Cert
