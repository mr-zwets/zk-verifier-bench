// Experimental WHIR security & BCH-2026 resource calculator tests (RULES §7).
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
      constraints: 53,
      maxDegree: 4,
      hasShift: true,
      publicValues: 12,
      zkMaskSumcheck: true,
    },
    zk: {
      declared: 'yes',
      blindingPoly: false,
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

test('whir_bits reports version and runs --demo as experimental, unreviewed', () => {
  const v = runWhir(['--version']);
  assert.equal(v.status, 0);
  assert.match(v.stdout.trim(), /^whir_bits \d+\.\d+\.\d+/);

  const demo = runWhir(['--demo']);
  assert.equal(demo.status, 0);
  assert.equal(demo.json.schema, 'whir-calc-v1');
  assert.equal(demo.json.status, 'experimental, unreviewed');
  assert.equal(demo.json.meetsFloor, true);
  assert.equal(demo.json.proofBytesPruned, 33331);
  assert.equal(demo.json.bch2026.fits_bch2026, true);
});

test('Goldilocks^3 M1 WHIR (lb0=9, k=(5,3), q=(23,16)) hits 130.64-bit Johnson soundness and 33,331 B raw proof', () => {
  const r = runSystem(baseSystem());
  assert.equal(r.status, 0, r.stderr || r.stdout);
  const rep = r.json;
  assert.equal(rep.status, 'experimental, unreviewed');
  assert.equal(rep.field, 'goldilocks');
  assert.equal(rep.extensionDegree, 3);
  assert.equal(rep.lambdaIop, 130.64);
  assert.equal(rep.bindingRound, 'r0_query');
  assert.deepEqual(rep.mus, [19, 9]);
  assert.equal(rep.lambda, 128);
  assert.equal(rep.strictDigest, 127.21);
  assert.equal(rep.meetsFloor, true);
  assert.deepEqual(rep.failures, []);
  assert.equal(rep.proofBytesPruned, 33331);
  assert.equal(rep.proofBytesUnpruned, 39772);
  assert.equal(rep.bch2026.n_inputs, 6);
  assert.equal(rep.bch2026.score_bytes, 43531);
  assert.equal(rep.bch2026.total_pad_B, 0);
  assert.equal(rep.bch2026.fits_bch2026, true);

  // Conservative single-shot (2^k - 1) multifold bound stays > 130 bits
  const cons = baseSystem();
  cons.whir.multifoldConservative = true;
  cons.whir.powBits.fold = [28, 28];
  const rc = runSystem(cons);
  assert.equal(rc.status, 0, rc.stderr || rc.stdout);
  assert.equal(rc.json.lambdaIop, 130.25);
  assert.equal(rc.json.meetsFloor, true);
});

test('sub-128-bit and failed-ZK WHIR parameter sets fail with exit code 1', () => {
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

  // Short leaf salt fails ZK hiding check when zk=yes
  const shortSalt = baseSystem({ zk: { declared: 'yes', blindingPoly: false, saltBytes: 8 } });
  const rzk = runSystem(shortSalt);
  assert.equal(rzk.status, 1);
  assert.equal(rzk.json.zk.ok, false);
  assert.match(rzk.json.failures.join('; '), /ZK hiding budget failed/);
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
