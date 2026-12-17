import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import test from 'node:test';
import {
  BLAKE3_IV, blake3Compress, buildM2Tree, deriveM2Statements, M2_FLAGS_NODE, M2_NOTE_COUNT,
  M2_PUBLIC_VALUES, M2_TREE_DEPTH, m2MerklePath, m2OtherTreeStatement, m2PublicSeed,
  m2PublicValues, m2StatementsJson, m2TreeJson, PRIVATE_SPEND_BLAKE3, wordsToBytes32,
} from './m2.js';
import { checkManifest, packageDir, parseTree, PKG } from './statements.js';
import { loadBenchmark, parseBoard } from './types.js';
import { statementCases } from './tamper.js';

const benchmark = loadBenchmark();

test('unmodified BLAKE3 empty-input test vector matches official specification', () => {
  // Official BLAKE3("") = af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262
  const out = blake3Compress(BLAKE3_IV, new Uint32Array(16), 0n, 0, M2_FLAGS_NODE);
  const hex = Buffer.from(wordsToBytes32(out)).toString('hex');
  assert.equal(hex, 'af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262');
});

test('benchmark trees T0 and T1: 1024 distinct notes, distinct nullifiers, consistent depth-20 Merkle root', () => {
  const t0 = buildM2Tree(0);
  const t1 = buildM2Tree(1);
  assert.notEqual(t0.rootHex, t1.rootHex);
  assert.equal(t0.notes.length, M2_NOTE_COUNT);
  assert.equal(t1.notes.length, M2_NOTE_COUNT);

  const leafSet = new Set(t0.notes.map((n) => n.leafIndex));
  const nfSet = new Set(t0.notes.map((n) => n.nfHex));
  assert.equal(leafSet.size, M2_NOTE_COUNT);
  assert.equal(nfSet.size, M2_NOTE_COUNT);

  // Check path verification on sample notes across the full tree and verify both 0/1 dirs occur at all 20 depths
  const seenZero = new Array(M2_TREE_DEPTH).fill(false);
  const seenOne = new Array(M2_TREE_DEPTH).fill(false);
  for (let i = 0; i < M2_NOTE_COUNT; i++) {
    const p = m2MerklePath(t0, i);
    assert.equal(p.sibs.length, M2_TREE_DEPTH);
    assert.equal(Buffer.from(wordsToBytes32(p.root)).toString('hex'), t0.rootHex);
    for (let d = 0; d < M2_TREE_DEPTH; d++) {
      if (p.dirs[d] === 0) seenZero[d] = true;
      else seenOne[d] = true;
    }
  }
  assert.ok(seenZero.every(Boolean) && seenOne.every(Boolean), 'every depth 0..19 must exercise both left and right siblings');
});

test('private-spend-blake3 board parses, is ranked, and has valid statement package + MANIFEST.sha256', () => {
  const cat = benchmark.categories['private-spend-blake3'];
  assert.ok(cat, 'benchmark.json must declare private-spend-blake3');
  assert.equal(cat.statement, PRIVATE_SPEND_BLAKE3);
  assert.equal(cat.open, true);
  assert.equal(cat.zeroKnowledgeRequired, true);
  assert.equal(cat.publicValues, M2_PUBLIC_VALUES);
  assert.equal(cat.package, 'statements/private-spend-blake3');

  const board = parseBoard(benchmark, 'private-spend-blake3.open-system.bch-2026.128');
  assert.deepEqual(board, {
    id: 'private-spend-blake3.open-system.bch-2026.128',
    category: 'private-spend-blake3',
    tier: 'open-system',
    regime: 'bch-2026',
    floor: 128,
    ranked: true,
  });

  const pkgDir = packageDir(benchmark, 'private-spend-blake3');
  const m = checkManifest(pkgDir);
  assert.deepEqual([m.changed, m.missing, m.unlisted], [[], [], []]);

  const t0 = parseTree(readFileSync(join(pkgDir, PKG.tree), 'utf8'));
  const t1 = parseTree(readFileSync(join(pkgDir, PKG.otherTree), 'utf8'));
  assert.equal(t0.depth, M2_TREE_DEPTH);
  assert.equal(t0.noteCount, M2_NOTE_COUNT);
  assert.deepEqual(t0.root, buildM2Tree(0).rootLanes);
  assert.deepEqual(t1.root, buildM2Tree(1).rootLanes);
  assert.equal(readFileSync(join(pkgDir, PKG.tree), 'utf8'), m2TreeJson(0));
  assert.equal(readFileSync(join(pkgDir, PKG.otherTree), 'utf8'), m2TreeJson(1));
  assert.equal(readFileSync(join(pkgDir, PKG.statements), 'utf8'), m2StatementsJson(benchmark.counts.public));
});

test('M2 public statements have 24 items, CashTokens at 03,07,11,15,19,23, and distinct T1 other-tree statement', () => {
  const specs = deriveM2Statements(m2PublicSeed(), 24);
  assert.equal(specs.length, 24);
  const tokenIndices = specs.filter((s) => s.outputs.some((o) => o.token !== undefined)).map((s) => s.index);
  assert.deepEqual(tokenIndices, [3, 7, 11, 15, 19, 23]);

  const pv0 = m2PublicValues(specs[0]!);
  assert.equal(pv0.length, 12);
  const other = m2OtherTreeStatement();
  assert.equal(other.tree, 1);
  assert.equal(other.note, specs[0]!.note);
  const pvOther = m2PublicValues(other);
  assert.notDeepEqual(pvOther.slice(0, 4), pv0.slice(0, 4));
  assert.notDeepEqual(pvOther.slice(4, 8), pv0.slice(4, 8));
  assert.deepEqual(pvOther.slice(8, 12), pv0.slice(8, 12));
});

test('statementCases generates NF hash bit-flips (no Goldilocks out-of-range) for private-spend-blake3/M2', () => {
  const specs = deriveM2Statements(m2PublicSeed(), 2);
  const runs = specs.map((s, i) => ({
    name: `public/0${i}`,
    request: {
      schema: 'stark-encode-req-v1' as const,
      statement: PRIVATE_SPEND_BLAKE3,
      set: 'open-system',
      format: 'whir-m2-blake3',
      publicValues: m2PublicValues(s),
      outputs: s.outputs,
      proofHex: '00'.repeat(64),
    },
    encoded: { schema: 'stark-encode-res-v1' as const, txs: [{ unlockings: ['01'] }] },
  }));
  const cases = statementCases(PRIVATE_SPEND_BLAKE3, 'whir-m2-blake3', runs, [], { field: 'goldilocks', digestBytes: 32 });
  const nfChanged = cases.filter((c) => c.family === 'statement:nf-changed');
  const nfOor = cases.filter((c) => c.family === 'statement:nf-out-of-range');
  assert.equal(nfChanged.length, 8); // 2 runs x 4 u64le NF words
  assert.equal(nfOor.length, 0);     // all 256-bit BLAKE3 digests are valid
});
