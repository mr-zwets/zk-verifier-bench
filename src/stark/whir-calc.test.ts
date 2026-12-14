// Experimental WHIR security & BCH-2026 resource calculator tests (RULES §7, Audit Finding M2).
// whir_bits.py is explicitly marked "experimental, unreviewed" and does not affect
// fixed-proof scoring or stark_bits.py.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { STARK_DIR } from './types.js';

const WHIR_CALC = join(STARK_DIR, 'calc/whir_bits.py');
const tmp = mkdtempSync(join(tmpdir(), 'whir-calc-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));

let seq = 0;

function baseSystem(overrides: Record<string, any> = {}): Record<string, any> {
  return {
    schema: 'whir-calc-input-v1',
    module: 'whir-crs',
    name: 'WHIR-GL3-M1-lb9-k53',
    field: 'goldilocks',
    extensionDegree: 3,
    hash: 'sha256',
    digestBytes: 32,
    whir: {
      m0: 15,
      logInvRate0: 9,
      foldFactors: [5, 3],
      domainShrink: [1],
      oodSamples: [1],
      queries: [23, 16],
      caps: [0, 0],
      powBits: {
        fold: [27, 28],
        ood: [0],
        query: [28, 28],
        combine: [0],
      },
      multifoldConservative: false,
    },
    outerAir: {
      name: 'M1-multilinear',
      logRows: 10,
      width: 16,
      nextCols: 8,
      constraints: 51,
      maxDegree: 4,
      hasShift: true,
      publicValues: 12,
      zkMaskSumcheck: true,
    },
    zk: {
      declared: 'yes',
      rowBlindingVar: true,
      blindingPoly: true,
      whirFoldLibraMask: true,
      saltBytes: 16,
    },
    ...overrides,
  };
}

function runWhir(args: string[]) {
  const res = spawnSync('python3', [WHIR_CALC, ...args], { encoding: 'utf8' });
  const json = res.stdout.trim().startsWith('{') ? JSON.parse(res.stdout) : null;
  return { status: res.status, stdout: res.stdout, stderr: res.stderr, json };
}

function runSystem(spec: Record<string, any>, extraArgs: string[] = []) {
  const file = join(tmp, `whir-${seq++}.json`);
  writeFileSync(file, JSON.stringify(spec, null, 2));
  return runWhir(['--system', file, ...extraArgs]);
}

const REQUIRED_ROUND_TERMS = [
  'outer_ali_batch',
  'outer_zerocheck_tau',
  'outer_zerocheck_sc',
  'outer_shift_beta',
  'outer_shift_sc',
  'outer_eval_batch',
  'outer_eta_batch',
  'r0_fold_pg',
  'r0_sumcheck',
  'r0_query',
  'r0_ood',
  'r0_combine',
  'r1_fold_pg',
  'r1_sumcheck',
  'r1_query',
  'final_sumcheck',
];

test('whir_bits reports version and runs --demo aligned with PROD_128 as experimental, unreviewed', () => {
  const v = runWhir(['--version']);
  assert.equal(v.status, 0);
  assert.match(v.stdout.trim(), /^whir_bits \d+\.\d+\.\d+/);

  const demo = runWhir(['--demo']);
  assert.equal(demo.status, 0, demo.stderr || demo.stdout);
  const rep = demo.json;
  assert.equal(rep.schema, 'whir-calc-v1');
  assert.equal(rep.status, 'experimental, unreviewed');
  assert.equal(rep.meetsFloor, true);
  assert.deepEqual(rep.failures, []);
  assert.equal(rep.lambdaIop, 130.48);
  assert.equal(rep.bindingRound, 'r0_query');
  assert.deepEqual(rep.mus, [16, 8]);
  assert.deepEqual(rep.pow.bitsPerSite, { fold0: 27, query0: 28, ood0: 0, combine0: 0, fold1: 28, query1: 28 });
  assert.equal(rep.byteBreakdown.outer_zk_mask, 120);
  assert.equal(rep.byteBreakdown.final_sumcheck, 336);
  assert.equal(rep.byteBreakdown.zk_blind_eval, 24);
  assert.equal(rep.byteBreakdown.whir_zk_mask, 48);
  assert.equal(rep.proofBytesPruned, 51443);
  assert.equal(rep.zk.ok, true);
  assert.equal(rep.bch2026.fits_bch2026, true);

  // Every interactive/Fiat-Shamir round has a finite bit figure and explicit theorem citation
  for (const term of [...REQUIRED_ROUND_TERMS, 'r0_zk_blind']) {
    assert.equal(typeof rep.rounds[term], 'number', `missing round ${term}`);
    assert.ok(Number.isFinite(rep.rounds[term]), `non-finite round ${term}`);
    assert.ok(typeof rep.theorems[term] === 'string' && rep.theorems[term] !== 'unknown', `missing theorem for ${term}`);
  }
  assert.equal(rep.rounds.final_sumcheck, 191);
});

test('Goldilocks^3 M1 WHIR matches exact byte model (+376 B over v0.3) and all 4 added non-binding round terms', () => {
  // Full ZK-remediated config (B1-B3 satisfied)
  const r = runSystem(baseSystem());
  assert.equal(r.status, 0, r.stderr || r.stdout);
  const rep = r.json;
  assert.equal(rep.status, 'experimental, unreviewed');
  assert.equal(rep.field, 'goldilocks');
  assert.equal(rep.extensionDegree, 3);
  assert.equal(rep.lambdaIop, 130.48);
  assert.equal(rep.bindingRound, 'r0_query');
  assert.deepEqual(rep.mus, [16, 8]);
  assert.equal(rep.lambda, 128);
  assert.equal(rep.strictDigest, 127.21);
  assert.equal(rep.meetsFloor, true);
  assert.deepEqual(rep.failures, []);
  assert.equal(rep.proofBytesPruned, 51443);
  assert.equal(rep.proofBytesUnpruned, 57884);
  assert.equal(rep.bch2026.fits_bch2026, true);

  // Alias ZK field names from OPEN-SYSTEM-WHIR.md (outerEvalBlinding, whirSumcheckMask) also pass
  const alias = baseSystem({
    zk: { declared: 'yes', outerEvalBlinding: true, blindingPoly: true, whirSumcheckMask: true, saltBytes: 16 },
  });
  const ra = runSystem(alias);
  assert.equal(ra.status, 0, ra.stderr || ra.stdout);
  assert.equal(ra.json.zk.ok, true);
  assert.equal(ra.json.proofBytesPruned, 51443);

  // whir-m1-v2 exact geometry: LSB X_0 folded at R0 step 0 + row-blinding x_10 (logRows=11, m0=16, lb0=10, k=(5,4), q=(21,15))
  const v2 = baseSystem({
    name: 'whir-m1-v2',
    outerAir: {
      name: 'M1-private-spend-v2',
      logRows: 11,
      width: 16,
      nextCols: 8,
      constraints: 51,
      maxDegree: 4,
      hasShift: true,
      publicValues: 12,
      zkMaskSumcheck: true,
    },
    whir: {
      m0: 16,
      logInvRate0: 10,
      foldFactors: [5, 4],
      domainShrink: [1],
      oodSamples: [1],
      queries: [21, 15],
      caps: [0, 0],
      powBits: { fold: [27, 28], ood: [0], query: [28, 28], combine: [0] },
    },
    zk: { declared: 'yes', rowBlindingVar: true, blindingPoly: false, foldedSelectorLsb: true, whirFoldLibraMask: true, saltBytes: 16 },
  });
  const rv2 = runSystem(v2);
  assert.equal(rv2.status, 0, rv2.stderr || rv2.stdout);
  assert.equal(rv2.json.meetsFloor, true);
  assert.equal(rv2.json.zk.ok, true);
  assert.equal(rv2.json.zk.checks.b1CompanionBlinding, true);
  assert.ok(rv2.json.lambdaIop >= 131.0, `expected >=131 bits, got ${rv2.json.lambdaIop}`);

  // Pre-remediation whir-m1 prototype geometry (no companion blinding poly, no WHIR Libra mask):
  // verifies exact +376 B wire byte total (33,331 + 336 + 40 = 33,707 B) and exact audit §3.2 round figures,
  // while failing ZK with explicit B1, B2, B3 errors.
  const proto = baseSystem({
    zk: { declared: 'yes', rowBlindingVar: false, blindingPoly: false, whirFoldLibraMask: false, saltBytes: 16 },
  });
  const rp = runSystem(proto);
  assert.equal(rp.status, 1);
  assert.equal(rp.json.lambdaIop, 130.64);
  assert.equal(rp.json.bindingRound, 'r0_query');
  assert.deepEqual(rp.json.mus, [19, 9]);
  assert.equal(rp.json.rounds.outer_ali_batch, 173.11);
  assert.equal(rp.json.rounds.outer_zerocheck_tau, 175.43);
  assert.equal(rp.json.rounds.outer_zerocheck_sc, 176.43);
  assert.equal(rp.json.rounds.outer_shift_beta, 175.94);
  assert.equal(rp.json.rounds.outer_shift_sc, 177.75);
  assert.equal(rp.json.rounds.outer_eval_batch, 174.23);
  assert.equal(rp.json.rounds.outer_eta_batch, 176.43);
  assert.equal(rp.json.rounds.final_sumcheck, 191);
  assert.equal(rp.json.byteBreakdown.outer_zk_mask, 120);
  assert.equal(rp.json.byteBreakdown.final_sumcheck, 336);
  assert.equal(rp.json.byteBreakdown.zk_blind_eval, 0);
  assert.equal(rp.json.byteBreakdown.whir_zk_mask, 0);
  assert.equal(rp.json.proofBytesPruned, 33707);
  assert.equal(rp.json.proofBytesUnpruned, 40148);
  assert.equal(rp.json.zk.ok, false);
  assert.equal(rp.json.zk.checks.b1CompanionBlinding, false);
  assert.equal(rp.json.zk.checks.b2RowBlindingVar, false);
  assert.equal(rp.json.zk.checks.b3WhirLibraMask, false);
  assert.match(rp.json.failures.join('\n'), /ZK B1 unmitigated/);
  assert.match(rp.json.failures.join('\n'), /ZK B2 unmitigated/);
  assert.match(rp.json.failures.join('\n'), /ZK B3 unmitigated/);

  // Conservative single-shot (2^k - 1) multifold bound stays > 130 bits
  const cons = baseSystem();
  cons.whir.multifoldConservative = true;
  cons.whir.powBits.fold = [28, 28];
  const rc = runSystem(cons);
  assert.equal(rc.status, 0, rc.stderr || rc.stdout);
  assert.ok(rc.json.lambdaIop >= 130);
  assert.equal(rc.json.meetsFloor, true);
});

test('ZK B1-B3 structural guards reject each unmitigated gap individually', () => {
  // Missing B1 (companion blinding poly)
  const noB1 = runSystem(baseSystem({ zk: { declared: 'yes', rowBlindingVar: true, blindingPoly: false, whirFoldLibraMask: true, saltBytes: 16 } }));
  assert.equal(noB1.status, 1);
  assert.equal(noB1.json.zk.ok, false);
  assert.equal(noB1.json.zk.checks.b1CompanionBlinding, false);
  assert.equal(noB1.json.zk.checks.b2RowBlindingVar, true);
  assert.equal(noB1.json.zk.checks.b3WhirLibraMask, true);
  assert.match(noB1.json.failures.join('; '), /ZK B1 unmitigated/);

  // Missing B2 (row-blinding variable for outer evaluations)
  const noB2 = runSystem(baseSystem({ zk: { declared: 'yes', rowBlindingVar: false, blindingPoly: true, whirFoldLibraMask: true, saltBytes: 16 } }));
  assert.equal(noB2.status, 1);
  assert.equal(noB2.json.zk.ok, false);
  assert.equal(noB2.json.zk.checks.b1CompanionBlinding, true);
  assert.equal(noB2.json.zk.checks.b2RowBlindingVar, false);
  assert.equal(noB2.json.zk.checks.b3WhirLibraMask, true);
  assert.match(noB2.json.failures.join('; '), /ZK B2 unmitigated/);

  // Missing B3 (WHIR fold Libra mask)
  const noB3 = runSystem(baseSystem({ zk: { declared: 'yes', rowBlindingVar: true, blindingPoly: true, whirFoldLibraMask: false, saltBytes: 16 } }));
  assert.equal(noB3.status, 1);
  assert.equal(noB3.json.zk.ok, false);
  assert.equal(noB3.json.zk.checks.b1CompanionBlinding, true);
  assert.equal(noB3.json.zk.checks.b2RowBlindingVar, true);
  assert.equal(noB3.json.zk.checks.b3WhirLibraMask, false);
  assert.match(noB3.json.failures.join('; '), /ZK B3 unmitigated/);

  // Short leaf salt fails ZK when zk=yes
  const shortSalt = runSystem(baseSystem({ zk: { declared: 'yes', rowBlindingVar: true, blindingPoly: true, whirFoldLibraMask: true, saltBytes: 8 } }));
  assert.equal(shortSalt.status, 1);
  assert.equal(shortSalt.json.zk.ok, false);
  assert.equal(shortSalt.json.zk.checks.saltAtLeast128, false);
  assert.match(shortSalt.json.failures.join('; '), /ZK salt below 128-bit floor/);

  // Declared non-ZK passes without requiring B1-B3 flags
  const noZk = runSystem(baseSystem({ zk: { declared: 'no', rowBlindingVar: false, blindingPoly: false, whirFoldLibraMask: false, saltBytes: 0 } }));
  assert.equal(noZk.status, 0, noZk.stderr || noZk.stdout);
  assert.equal(noZk.json.zk.ok, true);
  assert.equal(noZk.json.byteBreakdown.salts, 0);
  assert.equal(noZk.json.byteBreakdown.outer_zk_mask, 24); // sigma_shift only
});

test('sub-128-bit WHIR parameter sets fail with exit code 1', () => {
  // Too few queries drops below 128 bits
  const lowQ = baseSystem();
  lowQ.whir.queries = [15, 10];
  const rq = runSystem(lowQ);
  assert.equal(rq.status, 1);
  assert.equal(rq.json.meetsFloor, false);
  assert.ok(rq.json.lambdaIop < 128);
  assert.match(rq.json.failures[0], /< floor 128/);

  // 31-bit degree-4 field (KoalaBear^4, ~124-bit ext field) cannot reach 128-bit Johnson soundness
  const kb4 = baseSystem({
    name: 'WHIR-KB4-infeasible',
    field: 'koalabear',
    extensionDegree: 4,
  });
  kb4.whir.powBits = { fold: [28, 28], ood: [28], query: [28, 28], combine: [28] };
  const rkb = runSystem(kb4);
  assert.equal(rkb.status, 1);
  assert.equal(rkb.json.meetsFloor, false);
  assert.ok(rkb.json.lambdaIop < 128);
});

test('short digests, excessive PoW, unsupported hashes/modules, and malformed schemas are refused', () => {
  // 160-bit and 200-bit digests refused at 128-bit floor
  const d20 = runSystem(baseSystem({ digestBytes: 20 }));
  assert.equal(d20.status, 3);
  assert.match(d20.json.refused, /digest 20 B < floor minimum 32 B/);

  const d25 = runSystem(baseSystem({ digestBytes: 25 }));
  assert.equal(d25.status, 3);
  assert.match(d25.json.refused, /digest 25 B < floor minimum 32 B/);

  // 29-bit PoW exceeds 28-bit cap
  const pow29 = baseSystem();
  pow29.whir.powBits.query = [29, 28];
  const rp = runSystem(pow29);
  assert.equal(rp.status, 3);
  assert.match(rp.json.refused, /29 PoW bits at query\[0\] exceeds cap 28/);

  // Unsupported hash and module refused (exit 3)
  const badHash = runSystem(baseSystem({ hash: 'blake3' }));
  assert.equal(badHash.status, 3);
  assert.match(badHash.json.refused, /unsupported hash/);

  const badMod = runSystem(baseSystem({ module: 'fri' }));
  assert.equal(badMod.status, 3);
  assert.match(badMod.json.refused, /unsupported module/);

  // Malformed schema fails with BadInput (exit 2)
  const badSchema = runSystem(baseSystem({ schema: 'bad-schema' }));
  assert.equal(badSchema.status, 2);
  assert.match(badSchema.stderr, /expected schema "whir-calc-input-v1"/);
});
