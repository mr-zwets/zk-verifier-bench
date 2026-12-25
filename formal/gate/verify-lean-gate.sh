#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# verify-lean-gate.sh — Immutable Locked-Spec Lean 4 Anti-Gaming Gate
#
# Runs 4 deterministic, zero-tolerance checks:
#   1. Banned-token scan across ALL .lean files in formal/{soundness,cashvm,gate}
#      (after stripping Lean -- line comments and nested /- ... -/ block comments),
#      plus disk-vs-Lean SHA-256 parity check on shipped whir-m1-d13-v2, minivm-v2,
#      d28-p2-1tx-cap5, and whir-m2-blake3 bytes.
#   2. Clean `lake build` in formal/soundness, formal/cashvm, and formal/gate.
#   3. `#print axioms` audit on soundness/VerifyAxioms.lean, cashvm/VerifyAxioms.lean,
#      gate/CheckWhirD13V2.lean, gate/CheckMiniVmV2.lean, gate/CheckPlonky3D28.lean,
#      and gate/CheckWhirM2Blake3.lean —
#      asserting ONLY subsets of
#      {propext, Classical.choice, Quot.sound} (ZERO sorryAx, ZERO Lean.ofReduceBool,
#      ZERO Lean.trustCompiler, ZERO custom axioms).
#   4. Differential execution via `node formal/cashvm/test/diff-libauth.mjs` verifying
#      100% bit-exact parity between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`.
#
# The full gate needs several GB of memory and a long first build; a hosted runner was stopped
# in step 2. `--quick` runs step 1 and builds formal/soundness: it is not the gate.
# ==============================================================================

QUICK=0
case "${1:-}" in
  "") ;;
  --quick) QUICK=1 ;;
  *) echo "usage: verify-lean-gate.sh [--quick]" >&2; exit 2 ;;
esac

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FORMAL_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
BENCH_DIR="$(cd "${FORMAL_DIR}/.." && pwd)"

if [[ -d "/tmp/lean4/bin" ]]; then
  export PATH="/tmp/lean4/bin:${PATH}"
fi

echo "================================================================"
echo "  Lean 4 Anti-Gaming Gate — verifier.cash (whir-m1-d13-v2 + minivm-v2 + minivm-v3 + d28-p2-1tx-cap5 + whir-m2-blake3)"
echo "================================================================"
echo "Lean: $(lean --version)"
echo "Lake: $(lake --version)"
echo ""

# ------------------------------------------------------------------------------
# Step 1: Banned-token scan + disk byte integrity check
# ------------------------------------------------------------------------------
echo "[1/4] Scanning all .lean files for banned tokens & checking shipped bytes..."
node - "${FORMAL_DIR}" "${BENCH_DIR}" <<'NODE'
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");

const formalDir = process.argv[2];
const benchDir = process.argv[3];

function stripLeanComments(src) {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  let inStr = false;
  while (i < src.length) {
    const ch = src[i];
    const nxt = src[i + 1];
    if (blockDepth > 0) {
      if (ch === "/" && nxt === "-") { blockDepth++; out += "  "; i += 2; }
      else if (ch === "-" && nxt === "/") { blockDepth--; out += "  "; i += 2; }
      else { out += (ch === "\n" ? "\n" : " "); i++; }
    } else if (inStr) {
      if (ch === "\\" && i + 1 < src.length) { out += "  "; i += 2; }
      else if (ch === "\"") { inStr = false; out += "\""; i++; }
      else { out += (ch === "\n" ? "\n" : " "); i++; }
    } else {
      if (ch === "/" && nxt === "-") { blockDepth = 1; out += "  "; i += 2; }
      else if (ch === "-" && nxt === "-") {
        while (i < src.length && src[i] !== "\n") { out += " "; i++; }
      } else if (ch === "\"") {
        inStr = true; out += "\""; i++;
      } else {
        out += ch; i++;
      }
    }
  }
  return out;
}

function walkLean(dir, acc = []) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.name === ".lake" || ent.name === "node_modules") continue;
    const p = path.join(dir, ent.name);
    if (ent.isDirectory()) walkLean(p, acc);
    else if (ent.isFile() && ent.name.endsWith(".lean")) acc.push(p);
  }
  return acc;
}

const files = [
  ...walkLean(path.join(formalDir, "soundness")),
  ...walkLean(path.join(formalDir, "cashvm")),
  ...walkLean(path.join(formalDir, "air")),
  ...walkLean(path.join(formalDir, "gate")),
].sort();

const bannedPatterns = [
  { name: "sorry", re: /\bsorry\b/ },
  { name: "admit", re: /\badmit\b/ },
  { name: "native_decide", re: /\bnative_decide\b/ },
  { name: "axiom", re: /^\s*(?:private\s+|protected\s+)?axiom\b/m },
  { name: "unsafe", re: /\bunsafe\b/ },
  { name: "implemented_by", re: /\bimplemented_by\b/ },
  { name: "extern", re: /@\[[^\]]*\bextern\b/ },
];

let violations = 0;
for (const file of files) {
  const raw = fs.readFileSync(file, "utf8");
  const clean = stripLeanComments(raw);
  const lines = clean.split("\n");
  for (const { name, re } of bannedPatterns) {
    lines.forEach((line, idx) => {
      if (re.test(line)) {
        console.error(`FAIL: banned token '${name}' in ${path.relative(formalDir, file)}:${idx + 1}: ${line.trim()}`);
        violations++;
      }
    });
  }
}

if (violations > 0) {
  console.error(`Banned-token scan FAILED (${violations} violation(s)).`);
  process.exit(1);
}
console.log(`  PASS: ${files.length} .lean files scanned — 0 banned tokens.`);

// Verify disk shipped whir-m1-d13-v2 R.hex and blob1.hex match locked SHA-256 & sizes
const subDir = path.join(benchDir, "stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/code");
const rBuf = Buffer.from(fs.readFileSync(path.join(subDir, "R.hex"), "utf8").trim(), "hex");
const b1Buf = Buffer.from(fs.readFileSync(path.join(subDir, "blob1.hex"), "utf8").trim(), "hex");
const b1Sha = crypto.createHash("sha256").update(b1Buf).digest("hex");
const expectedSha = "157cdeae7401ce0dc93b9042dfa730b70b2dbeb06f2e19a780a847331f0e6f26";
if (rBuf.length !== 70 || b1Buf.length !== 9528 || b1Sha !== expectedSha) {
  console.error(`FAIL: shipped whir-m1-d13-v2 disk artifact mismatch (R=${rBuf.length}B, blob1=${b1Buf.length}B, sha256=${b1Sha})`);
  process.exit(1);
}
console.log(`  PASS: shipped whir-m1-d13-v2 disk bytes match locked SHA-256 (${b1Sha}).`);

// Verify disk shipped minivm-v2 R.hex and blob1.hex match locked SHA-256 & sizes
const mv2Dir = path.join(benchDir, "stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code");
const mv2RBuf = Buffer.from(fs.readFileSync(path.join(mv2Dir, "R.hex"), "utf8").trim(), "hex");
const mv2B1Buf = Buffer.from(fs.readFileSync(path.join(mv2Dir, "blob1.hex"), "utf8").trim(), "hex");
const mv2RSha = crypto.createHash("sha256").update(mv2RBuf).digest("hex");
const mv2B1Sha = crypto.createHash("sha256").update(mv2B1Buf).digest("hex");
const expectedMv2RSha = "8e12fe428d9a36c032fe2fa38f635b98f75193046a6427ef3456412f0cb9a5db";
const expectedMv2B1Sha = "bf8e07e768543236ac6f0b5be3c0c7700c3896e081de63a87f9e1e9f11bdb58f";
if (mv2RBuf.length !== 70 || mv2B1Buf.length !== 8834 || mv2RSha !== expectedMv2RSha || mv2B1Sha !== expectedMv2B1Sha) {
  console.error(`FAIL: shipped minivm-v2 disk artifact mismatch (R=${mv2RBuf.length}B sha=${mv2RSha}, blob1=${mv2B1Buf.length}B sha=${mv2B1Sha})`);
  process.exit(1);
}
console.log(`  PASS: shipped minivm-v2 disk bytes match locked SHA-256 (R=${mv2RSha}, blob1=${mv2B1Sha}).`);

// Verify disk shipped minivm-v3 R.hex and blob1.hex match locked SHA-256 & sizes
const mv3Dir = path.join(benchDir, "stark/submission/general-program.open-system.bch-2026.128/minivm-v3/code");
const mv3RBuf = Buffer.from(fs.readFileSync(path.join(mv3Dir, "R.hex"), "utf8").trim(), "hex");
const mv3B1Buf = Buffer.from(fs.readFileSync(path.join(mv3Dir, "blob1.hex"), "utf8").trim(), "hex");
const mv3RSha = crypto.createHash("sha256").update(mv3RBuf).digest("hex");
const mv3B1Sha = crypto.createHash("sha256").update(mv3B1Buf).digest("hex");
const expectedMv3RSha = "a632af9f91af5990539ef94e062cccfeb0c1f2781ce2708ad695cb2fea21523d";
const expectedMv3B1Sha = "98c5ae714623fb3d7a316f041ee97471beb8ccfac8a5f95abcb2a49ef48bb444";
if (mv3RBuf.length !== 70 || mv3B1Buf.length !== 8967 || mv3RSha !== expectedMv3RSha || mv3B1Sha !== expectedMv3B1Sha) {
  console.error(`FAIL: shipped minivm-v3 disk artifact mismatch (R=${mv3RBuf.length}B sha=${mv3RSha}, blob1=${mv3B1Buf.length}B sha=${mv3B1Sha})`);
  process.exit(1);
}
console.log(`  PASS: shipped minivm-v3 disk bytes match locked SHA-256 (R=${mv3RSha}, blob1=${mv3B1Sha}).`);

// Verify disk shipped d28-p2-1tx-cap5 R.hex and blob1.hex match locked SHA-256 & sizes
const p3Dir = path.join(benchDir, "stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5/code");
const p3RBuf = Buffer.from(fs.readFileSync(path.join(p3Dir, "R.hex"), "utf8").trim(), "hex");
const p3B1Buf = Buffer.from(fs.readFileSync(path.join(p3Dir, "blob1.hex"), "utf8").trim(), "hex");
const p3PrefBuf = Buffer.concat([Buffer.from([0x4d, 0xba, 0x1f]), p3B1Buf]);
const p3RSha = crypto.createHash("sha256").update(p3RBuf).digest("hex");
const p3B1Sha = crypto.createHash("sha256").update(p3B1Buf).digest("hex");
const p3PrefSha = crypto.createHash("sha256").update(p3PrefBuf).digest("hex");
const expectedP3RSha = "d03fa09034acd2c7bc0e15d594de619910e2e021c6afd3a1c6e7b4c8369d7168";
const expectedP3B1Sha = "ac1e42d3e1ddf76e532823ae5100a702f0a16988124cd1ac9d002400d624bb0d";
const expectedP3PrefSha = "df991079a7dcb67652d3a3039a9e322414a610a72f4d8c5b43f36358ce8546f8";
if (p3RBuf.length !== 50 || p3B1Buf.length !== 8122 || p3RSha !== expectedP3RSha || p3B1Sha !== expectedP3B1Sha || p3PrefSha !== expectedP3PrefSha) {
  console.error(`FAIL: shipped d28-p2-1tx-cap5 disk artifact mismatch (R=${p3RBuf.length}B sha=${p3RSha}, blob1=${p3B1Buf.length}B sha=${p3B1Sha}, prefSha=${p3PrefSha})`);
  process.exit(1);
}
console.log(`  PASS: shipped d28-p2-1tx-cap5 disk bytes match locked SHA-256 (R=${p3RSha}, blob1=${p3B1Sha}, pref=${p3PrefSha}).`);

// Verify disk shipped whir-m2-blake3 R.hex, blob1.hex, and blob2.hex match locked SHA-256 & sizes
const m2Dir = path.join(benchDir, "stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3/code");
const m2RBuf = Buffer.from(fs.readFileSync(path.join(m2Dir, "R.hex"), "utf8").trim(), "hex");
const m2B1Buf = Buffer.from(fs.readFileSync(path.join(m2Dir, "blob1.hex"), "utf8").trim(), "hex");
const m2B2Buf = Buffer.from(fs.readFileSync(path.join(m2Dir, "blob2.hex"), "utf8").trim(), "hex");
const m2RSha = crypto.createHash("sha256").update(m2RBuf).digest("hex");
const m2B1Sha = crypto.createHash("sha256").update(m2B1Buf).digest("hex");
const m2B2Sha = crypto.createHash("sha256").update(m2B2Buf).digest("hex");
const expectedM2RSha = "0d5a9f8de9d7a76ca4b5cf59fd7c3794939ef21f1040e3c280db67aa39a18247";
const expectedM2B1Sha = "6d62a4a5e0174d97a8b07fcf1c973e957f003f0996c62e3712d9f17c8caa200a";
const expectedM2B2Sha = "4e32c8d5c0bfcc5143dd1de9e7b25077a281a663a635b2201033d226d4390003";
if (m2RBuf.length !== 70 || m2B1Buf.length !== 9399 || m2B2Buf.length !== 5329 ||
    m2RSha !== expectedM2RSha || m2B1Sha !== expectedM2B1Sha || m2B2Sha !== expectedM2B2Sha) {
  console.error(`FAIL: shipped whir-m2-blake3 disk artifact mismatch (R=${m2RBuf.length}B sha=${m2RSha}, blob1=${m2B1Buf.length}B sha=${m2B1Sha}, blob2=${m2B2Buf.length}B sha=${m2B2Sha})`);
  process.exit(1);
}
console.log(`  PASS: shipped whir-m2-blake3 disk bytes match locked SHA-256 (R=${m2RSha}, blob1=${m2B1Sha}, blob2=${m2B2Sha}).`);
NODE

# ------------------------------------------------------------------------------
# Step 2: Build formal/soundness, formal/cashvm, formal/air, and formal/gate
# ------------------------------------------------------------------------------
echo ""
if [[ "${QUICK}" == 1 ]]; then
  echo "[quick] Building formal/soundness only..."
  (cd "${FORMAL_DIR}/soundness" && lake build)
  echo ""
  echo "QUICK CHECK PASSED: banned tokens, shipped bytes, soundness build."
  echo "NOT RUN: the cashvm, air and gate builds, the axiom audits and the libauth parity test."
  echo "Only a run without --quick is the Lean gate."
  exit 0
fi

echo "[2/4] Building Lean 4 packages (soundness, cashvm, air, gate)..."
lake -d "${FORMAL_DIR}/soundness" build
lake -d "${FORMAL_DIR}/cashvm" build
lake -d "${FORMAL_DIR}/air" build
lake -d "${FORMAL_DIR}/gate" build
echo "  PASS: all 4 Lake packages built cleanly."

# ------------------------------------------------------------------------------
# Step 3: Strict #print axioms audit
# ------------------------------------------------------------------------------
echo ""
echo "[3/4] Running strict #print axioms audits..."

audit_axioms() {
  local pkg_dir="$1"
  local lean_file="$2"
  local label="$3"
  local out
  out="$(lake -d "${pkg_dir}" env lean "${lean_file}" 2>&1)"
  printf '%s\n' "${out}" | node -e '
const fs = require("fs");
const label = process.argv[1];
const text = fs.readFileSync(0, "utf8");
const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);

// Join multi-line #print axioms outputs into logical lines
const lines = [];
for (const raw of text.split(/\r?\n/)) {
  const trimmed = raw.trim();
  if (!trimmed) continue;
  if (trimmed.startsWith("\x27") || trimmed.startsWith("error:") || trimmed.startsWith("warning:")) {
    lines.push(trimmed);
  } else if (lines.length > 0) {
    lines[lines.length - 1] += " " + trimmed;
  } else {
    lines.push(trimmed);
  }
}

let audited = 0;
let bad = 0;
for (const line of lines) {
  if (line.startsWith("error:")) {
    console.error("  FAIL (" + label + "): " + line);
    bad++;
    continue;
  }
  const mNone = line.match(/^\x27([^\x27]+)\x27 does not depend on any axioms$/);
  if (mNone) { audited++; continue; }
  const mDep = line.match(/^\x27([^\x27]+)\x27 depends on axioms: \[([^\]]*)\]$/);
  if (mDep) {
    audited++;
    const thm = mDep[1];
    const axs = mDep[2].split(",").map(s => s.trim()).filter(Boolean);
    const illegal = axs.filter(a => !allowed.has(a));
    if (illegal.length > 0) {
      console.error("  FAIL (" + label + "): theorem " + thm + " uses disallowed axiom(s): " + illegal.join(", "));
      bad++;
    }
    continue;
  }
  if (line.startsWith("warning:")) {
    console.error("  FAIL (" + label + "): unexpected warning: " + line);
    bad++;
  }
}

if (audited === 0) {
  console.error("  FAIL (" + label + "): 0 theorems audited!");
  process.exit(1);
}
if (bad > 0) {
  console.error("  FAIL (" + label + "): " + bad + " axiom/build violation(s).");
  process.exit(1);
}
console.log("  PASS (" + label + "): " + audited + " audited theorems — standard Lean axioms only.");
' "${label}"
}

audit_axioms "${FORMAL_DIR}/soundness" "${FORMAL_DIR}/soundness/VerifyAxioms.lean" "formal/soundness"
audit_axioms "${FORMAL_DIR}/cashvm"    "${FORMAL_DIR}/cashvm/VerifyAxioms.lean"    "formal/cashvm"
audit_axioms "${FORMAL_DIR}/air"       "${FORMAL_DIR}/air/VerifyAxioms.lean"       "formal/air (Layer 3 AIR => G1/M1)"
audit_axioms "${FORMAL_DIR}/gate"      "${FORMAL_DIR}/gate/CheckWhirD13V2.lean"    "formal/gate (whir-m1-d13-v2 locked spec)"
audit_axioms "${FORMAL_DIR}/gate"      "${FORMAL_DIR}/gate/CheckMiniVmV2.lean"     "formal/gate (minivm-v2 locked spec)"
audit_axioms "${FORMAL_DIR}/gate"      "${FORMAL_DIR}/gate/CheckMiniVmV3.lean"     "formal/gate (minivm-v3 locked spec)"
audit_axioms "${FORMAL_DIR}/gate"      "${FORMAL_DIR}/gate/CheckPlonky3D28.lean"   "formal/gate (d28-p2-1tx-cap5 locked spec)"
audit_axioms "${FORMAL_DIR}/gate"      "${FORMAL_DIR}/gate/CheckWhirM2Blake3.lean" "formal/gate (whir-m2-blake3 locked spec)"

# ------------------------------------------------------------------------------
# Step 4: Differential bit-exact parity vs patched @bitauth/libauth
# ------------------------------------------------------------------------------
echo ""
echo "[4/4] Running differential parity test suite vs patched @bitauth/libauth..."
node "${FORMAL_DIR}/cashvm/test/diff-libauth.mjs"

echo ""
echo "================================================================"
echo "  ALL 4 ANTI-GAMING GATE CHECKS PASSED (EXIT 0)"
echo "================================================================"
