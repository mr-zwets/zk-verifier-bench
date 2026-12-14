// Unit tests for general-program/G1 reference ISA, 4 benchmark programs, statement package,
// open-prover validation, freshPlan, and statement-level tamper generation.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { freshPlan } from './fresh.js';
import {
  bytes32ToU64Lanes, decodeG1Program, deriveG1Statements, encodeG1Program, executeG1,
  G1_P, G1_PROGRAM_ESCROW, G1_PROGRAM_FIBONACCI, G1_PROGRAM_HASH_CHAIN, G1_PROGRAM_ROLLUP,
  G1_PROGRAMS, G1_PUBLIC_VALUES, g1PublicSeed, g1PublicValues, g1StatementsJson,
  GENERAL_PROGRAM, OP_HALT,
} from './g1.js';
import { proveRequestOf, validateOpenProveResponse } from './open-prover.js';
import { checkManifest, packageDir } from './statements.js';
import { statementCases, type HonestRun } from './tamper.js';
import { loadBenchmark, StarkFailure } from './types.js';

const b = loadBenchmark();

test('G1 canonical programs match pinned PROG_HASHes and roundtrip through decodeG1Program', () => {
  assert.equal(G1_PROGRAM_ROLLUP.hashHex, 'f070aa09156bc7fdbe59aaa585a1cae6757fdbfa9cd317f7590f25ebfc33bd6b');
  assert.equal(G1_PROGRAM_FIBONACCI.hashHex, '631de153c050c1dbac03f6b90bd4caf20e12655ed7ea6b068cf8b40f11aa0022');
  assert.equal(new Set(G1_PROGRAMS.map((p) => p.hashHex)).size, 4);
  for (const p of G1_PROGRAMS) {
    assert.equal(p.bytes.length, 320);
    const dec = decodeG1Program(p.bytes, p.name);
    assert.equal(dec.hashHex, p.hashHex);
    assert.equal(dec.hex, p.hex);
  }
  // forbidden opcode 13 rejected
  const badOp = G1_PROGRAM_FIBONACCI.bytes.slice();
  badOp[0] = 13;
  assert.throws(() => decodeG1Program(badOp), /forbidden opcode/);
  // non-canonical immediate >= P rejected
  const badImm = G1_PROGRAM_FIBONACCI.bytes.slice();
  badImm.fill(0xff, 64, 72);
  assert.throws(() => decodeG1Program(badImm), /PROG_IMM/);
  // wrong length rejected
  assert.throws(() => decodeG1Program(new Uint8Array(10)), /320 bytes/);
});

test('G1 reference interpreter matches known outputs and rejects invalid witnesses', () => {
  const r1 = executeG1(G1_PROGRAM_ROLLUP, [500n, 200n, 100n, 0x123456789abcdef0n], [150n, 120n]);
  assert.deepEqual(r1.stateOut, [350n, 230n, 220n, 1573813268157019329n]);
  assert.equal(r1.haltCycle, 51);
  // Balance underflow (amt1 = 600 > bal_A = 500) must fail ASSERT_Z
  assert.throws(() => executeG1(G1_PROGRAM_ROLLUP, [500n, 200n, 100n, 0x123456789abcdef0n], [600n, 100n]), /ASSERT_Z/);

  const r2 = executeG1(G1_PROGRAM_FIBONACCI, [0n, 1n, 8n, 0x4243482032303236n], []);
  assert.deepEqual(r2.stateOut, [21n, 34n, 714n, 14388491770639998956n]);
  assert.equal(r2.haltCycle, 60);

  // Hash preimage chain changes output when secret changes
  const c1 = executeG1(G1_PROGRAM_HASH_CHAIN, [10n, 20n, 5n, 30n], [111n, 222n]);
  const c2 = executeG1(G1_PROGRAM_HASH_CHAIN, [10n, 20n, 5n, 30n], [112n, 222n]);
  assert.notDeepEqual(c1.stateOut, c2.stateOut);

  // Escrow settle rejects bid < reserve
  const eOk = executeG1(G1_PROGRAM_ESCROW, [200n, 25n, 500n, 999n], [250n]);
  assert.equal(eOk.stateOut[0], 725n);
  assert.equal(eOk.stateOut[2], 725n);
  assert.throws(() => executeG1(G1_PROGRAM_ESCROW, [200n, 25n, 500n, 999n], [150n]), /ASSERT_Z/);

  // Non-halting program fails
  const inf = encodeG1Program('loop', [{ op: 6, dst: 0, src: 0, imm: 1n }, { op: 8, dst: 0, src: 0, imm: 1n }, { op: OP_HALT, dst: 0, src: 0, imm: 0n }]);
  assert.throws(() => executeG1(inf, [0n, 0n, 0n, 0n], []), /did not reach HALT/);
});

test('G1 public and fresh statements cover all 4 programs x 4 output profiles evenly', () => {
  const pub = deriveG1Statements(g1PublicSeed(), 24);
  assert.equal(pub.length, 24);
  const progCounts = [0, 0, 0, 0];
  const profCounts = [0, 0, 0, 0];
  const tokenIndices: number[] = [];
  for (const s of pub) {
    progCounts[s.programIndex]!++;
    profCounts[s.profile]!++;
    if (s.outputs.some((o) => o.token)) tokenIndices.push(s.index);
    assert.ok(s.haltCycle < 64);
    assert.equal(g1PublicValues(s).length, G1_PUBLIC_VALUES);
  }
  assert.deepEqual(progCounts, [6, 6, 6, 6]);
  assert.deepEqual(profCounts, [6, 6, 6, 6]);
  assert.deepEqual(tokenIndices, [3, 7, 11, 15, 19, 23]);

  // Fresh plan on a 16-statement seed covers every (programIndex, profile) pair exactly once
  const fresh = freshPlan({
    plan: {
      schema: 'stark-plan-v1',
      id: 'dummy',
      board: { id: 'general-program.open-system.bch-2026.128', category: 'general-program', tier: 'open-system', regime: 'bch-2026', floor: 128, ranked: true },
      set: null,
      licence: 'MIT',
      code: [],
      funding: [],
      txs: [],
    },
    planSha256: '11'.repeat(32),
    codeHashes: ['22'.repeat(32)],
    proverHashes: ['33'.repeat(32)],
  }, b);
  assert.equal(fresh.g1Specs?.length, 16);
  const pairs = new Set(fresh.g1Specs!.map((s) => `${s.programIndex}:${s.profile}`));
  assert.equal(pairs.size, 16);
});

test('stark/statements/general-program package matches MANIFEST.sha256 and g1StatementsJson', () => {
  const dir = packageDir(b, 'general-program');
  const chk = checkManifest(dir);
  assert.deepEqual(chk.changed, []);
  assert.deepEqual(chk.missing, []);
  assert.deepEqual(chk.unlisted, []);
  assert.equal(readFileSync(join(dir, 'statements.json'), 'utf8'), g1StatementsJson(b.counts.public));
});

test('open-prover validation and tamper statementCases work for general-program/G1', () => {
  const seed = g1PublicSeed();
  const seedHex = seed.toString('hex');
  const specs = deriveG1Statements(seed, 4);
  const s0 = specs[0]!;
  const req0 = proveRequestOf(GENERAL_PROGRAM, s0, seedHex);
  assert.equal(req0.statement, GENERAL_PROGRAM);
  assert.ok('progBytesHex' in req0 && req0.progBytesHex === s0.progBytesHex);

  const pv0 = g1PublicValues(s0);
  const okRaw = { schema: 'stark-open-prove-res-v1', format: 'minivm-whir-v1', publicValues: pv0, proofHex: 'aa'.repeat(64) };
  const vec0 = validateOpenProveResponse(okRaw, { statement: GENERAL_PROGRAM, spec: s0, seedHex, proverMeta: { tier: 'open-system' } });
  assert.equal(vec0.publicValues.length, 16);
  assert.deepEqual(vec0.publicValues, pv0);

  // Tampering any of PROG_HASH, STATE_IN, STATE_OUT, CTX must be rejected by validateOpenProveResponse
  for (const idx of [0, 4, 8, 12]) {
    const bad = pv0.slice();
    bad[idx] = ((BigInt(bad[idx]!) + 1n) % G1_P).toString();
    assert.throws(
      () => validateOpenProveResponse({ ...okRaw, publicValues: bad }, { statement: GENERAL_PROGRAM, spec: s0, seedHex, proverMeta: {} }),
      StarkFailure,
      `publicValues[${idx}] tampering must fail`,
    );
  }

  // Statement tamper cases include prog-hash, state-in, state-out, state-out-of-range, and cross-program swap
  const runs: HonestRun[] = specs.slice(0, 2).map((s, i) => ({
    name: `public/0${i}`,
    request: { proofHex: 'aa'.repeat(64), publicValues: g1PublicValues(s), outputs: s.outputs },
    encoded: { txs: [] },
  }));
  const cases = statementCases(GENERAL_PROGRAM, 'minivm-whir-v1', runs, [], { field: 'goldilocks', digestBytes: 32 });
  assert.equal(cases.filter((c) => c.family === 'statement:prog-hash-changed').length, 8);
  assert.equal(cases.filter((c) => c.family === 'statement:state-in-changed').length, 8);
  assert.equal(cases.filter((c) => c.family === 'statement:state-out-changed').length, 8);
  assert.equal(cases.filter((c) => c.family === 'statement:state-out-of-range').length, 16);
  assert.equal(cases.filter((c) => c.family === 'statement:proof-A-statement-B').length, 2);
  // Sanity: bytes32ToU64Lanes matches progHashHex
  assert.deepEqual(bytes32ToU64Lanes(Uint8Array.from(Buffer.from(s0.progHashHex, 'hex'))), pv0.slice(0, 4));
});
