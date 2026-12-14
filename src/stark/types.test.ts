// stark/benchmark.json and its schema (HARNESS-CHANGES task 4).
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { BENCHMARK_PATH, hashIterationLimit, loadBenchmark, opCostBudget, parseBoard, resolveSet, SchemaError, setInfo, validateBenchmark, validateEncodeResponse } from './types.js';

const b = loadBenchmark();
const raw = (): any => JSON.parse(readFileSync(BENCHMARK_PATH, 'utf8'));
const OPEN = 'private-spend.fixed-proof.bch-2026.128';

test('benchmark.json holds the figures of RULES.md', () => {
  assert.deepEqual(b.counts, { public: 24, fresh: 16, promotion: 100 });
  assert.equal(b.limits.entryFiles, 64);
  assert.equal(b.limits.entryBytes, 8_000_000);
  assert.equal(b.limits.scorerThreads, 8);
  assert.equal(b.limits.scorerMemoryGb, 16);
  assert.equal(b.limits.scorerMinutes, 60);
  assert.equal(b.powCapBitsPerSite, 28);
  assert.deepEqual(Object.keys(b.sets).sort(), ['Z128+cap=0', 'Z128+cap=3', 'Z128+cap=5', 'Z128+cap=7']);
  const r = b.regimes['bch-2026']!;
  assert.equal(r.maxUnlockingBytes, 10_000);
  assert.equal(r.maxTransactionBytes, 100_000);
  assert.equal(opCostBudget(r, 10_000), (41 + 10_000) * 800);
  assert.equal(hashIterationLimit(r, 8322), 4181);
  assert.equal(b.regimes['txv5']!.ranked, false);
  assert.equal(b.floors['128']!.minDigestBytes, 32);
  assert.equal(b.floors['100']!.minDigestBytes, 25);
});

test('the open board parses and is ranked', () => {
  const board = parseBoard(b, OPEN);
  assert.deepEqual(board, { id: OPEN, category: 'private-spend', tier: 'fixed-proof', regime: 'bch-2026', floor: 128, ranked: true });
  assert.equal(resolveSet(b, board, 'Z128+cap=5')!.set.capHeight, 5);
  assert.equal(parseBoard(b, 'private-spend.fixed-proof.txv5.128').ranked, false);
  assert.equal(parseBoard(b, 'private-spend.fixed-proof.bch-2026.100').ranked, false);
});

test('an unknown board is refused', () => {
  for (const id of [
    'private-spend.fixed-proof.bch-2027.128', // regime
    'public-spend.fixed-proof.bch-2026.128', // category
    'private-spend.best-proof.bch-2026.128', // tier
    'private-spend.fixed-proof.bch-2026.80', // floor
    'private-spend.fixed-proof.bch-2026', // three parts
    'private-spend.fixed-proof.bch-2026.128.x', // five parts
    'private-spend.fixed-proof.bch-2026.constructor', // not an own key of the registry
    '',
  ]) assert.throws(() => parseBoard(b, id), SchemaError, id);
  assert.throws(() => parseBoard(b, 128), SchemaError);
});

test('a closed category is refused', () => {
  const withClosed = { ...b, categories: { ...b.categories, 'closed-cat': { statement: 'closed-cat/X1', open: false, zeroKnowledgeRequired: false, publicValues: null } } };
  assert.throws(() => parseBoard(withClosed, 'closed-cat.fixed-proof.bch-2026.128'), /closed/);
});

test('general-program open-system board parses and is ranked', () => {
  const board = parseBoard(b, 'general-program.open-system.bch-2026.128');
  assert.deepEqual(board, { id: 'general-program.open-system.bch-2026.128', category: 'general-program', tier: 'open-system', regime: 'bch-2026', floor: 128, ranked: true });
  assert.equal(resolveSet(b, board, undefined), null);
});

test('an unknown or misplaced set is refused', () => {
  const board = parseBoard(b, OPEN);
  assert.throws(() => resolveSet(b, board, 'Z128+cap=9'), /cap=9 is outside 0 … 8/);
  assert.throws(() => resolveSet(b, board, 'toString'), /unknown parameter set/);
  assert.throws(() => resolveSet(b, board, 'Q256+cap=5'), /unknown parameter set/);
  assert.throws(() => resolveSet(b, board, undefined), SchemaError);
  // a 128-bit set on the 100-bit board
  assert.throws(() => resolveSet(b, parseBoard(b, 'private-spend.fixed-proof.bch-2026.100'), 'Z128+cap=5'), /128-bit floor, not 100/);
  // an open-system entry names no set
  const open = parseBoard(b, 'private-spend.open-system.bch-2026.128');
  assert.equal(resolveSet(b, open, undefined), null);
  assert.throws(() => resolveSet(b, open, 'Z128+cap=5'), /names no parameter set/);
});

test('a malformed registry is refused', () => {
  const cases: [string, (x: any) => void][] = [
    ['unknown top-level key', (x) => { x.extra = 1; }],
    ['wrong schema', (x) => { x.schema = 'stark-benchmark-v0'; }],
    ['set of an unknown category', (x) => { x.sets['Z128+cap=5'].category = 'nope'; }],
    ['set of an unknown floor', (x) => { x.sets['Z128+cap=5'].floor = 96; }],
    ['regime with an unknown VM', (x) => { x.regimes['bch-2026'].vm = 'bsv'; }],
    ['missing limit', (x) => { delete x.limits.entryFiles; }],
    ['fractional count', (x) => { x.counts.public = 24.5; }],
    ['missing tier', (x) => { delete x.tiers['open-system']; }],
  ];
  for (const [name, mutate] of cases) {
    const x = raw();
    mutate(x);
    assert.throws(() => validateBenchmark(x), SchemaError, name);
  }
  assert.doesNotThrow(() => validateBenchmark(raw()));
});

test('an encoder answer is checked field by field', () => {
  const good = { txs: [{ unlockings: ['51', ''] }, { unlockings: ['00'], outputs: [{ lockingBytecode: '6a', valueSatoshis: '5000', token: { category: '11'.repeat(32), capability: 'none', commitment: '01' } }] }] };
  assert.deepEqual(validateEncodeResponse(good), good);
  for (const bad of [
    {}, { txs: {} }, { txs: [{}] }, { txs: [{ unlockings: ['5'] }] }, { txs: [{ unlockings: ['ZZ'] }] }, { txs: [{ unlockings: [], extra: 1 }] },
    { txs: [{ unlockings: [], outputs: [{ lockingBytecode: '6a' }] }] },
    { txs: [{ unlockings: [], outputs: [{ lockingBytecode: '6a', valueSatoshis: '-1' }] }] },
    { txs: [{ unlockings: [], outputs: [{ lockingBytecode: '6a', valueSatoshis: '1', token: { category: '11' } }] }] },
  ]) assert.throws(() => validateEncodeResponse(bad), SchemaError, JSON.stringify(bad));
});

test('the registry names the pinned prover, the calculator and the statement package', () => {
  assert.equal(b.prover.crate, 'pq-stark-batch-prover');
  assert.match(b.prover.srcSha256, /^[0-9a-f]{64}$/);
  assert.deepEqual(b.calc, { script: 'calc/stark_bits.py', version: '1.0.0' });
  assert.equal(b.categories['private-spend']!.package, 'statements/private-spend');
  assert.equal(b.categories['general-program']!.package, 'statements/general-program');
  assert.equal(b.categories['general-program']!.open, true);
  assert.equal(b.categories['general-program']!.publicValues, 16);
  for (const [name, set] of Object.entries(b.sets)) assert.equal(set.vk, `statements/private-spend/vk/${name}.json`);
  const bad: [string, (x: any) => void][] = [
    ['no prover', (x) => { delete x.prover; }],
    ['a short source hash', (x) => { x.prover.srcSha256 = 'abcd'; }],
    ['an unknown prover key', (x) => { x.prover.url = 'https://example.org'; }],
    ['a calculator outside stark/', (x) => { x.calc.script = '../calc.py'; }],
    ['an absolute package path', (x) => { x.categories['private-spend'].package = '/tmp/statements'; }],
  ];
  for (const [name, mutate] of bad) {
    const x = raw();
    mutate(x);
    assert.throws(() => validateBenchmark(x), SchemaError, name);
  }
});

test('declared sets (RULES §2.3): one canonical name per set, values inside the family\'s range', () => {
  const board = parseBoard(b, OPEN);
  // a registered name is also the canonical name of a family member; the registry entry wins
  assert.equal(resolveSet(b, board, 'Z128+cap=5')!.set.declared, undefined);
  const b28 = resolveSet(b, board, 'Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28')!;
  assert.deepEqual(b28.set.declared, { family: 'Z128', values: { cap: 5, lb: 12, lf: 8, arity: 3, q: 18, qpow: 23, cpow: 13, bpow: 28 } });
  assert.deepEqual([b28.set.category, b28.set.floor, b28.set.format, b28.set.capHeight, b28.set.vk], ['private-spend', 128, 'p3b-v1', 5, '']);
  assert.equal(setInfo(b, 'Z128+cap=4').declared?.values.cap, 4);
  for (const [name, pattern] of [
    ['Z128+lb=12+cap=5', /write "Z128\+cap=5\+lb=12"/],          // order
    ['Z128+cap=5+q=24', /write "Z128\+cap=5"/],                     // a default written out
    ['Z128+lb=12', /write "Z128\+cap=0\+lb=12"/],                 // the cap always
    ['Z128+cap=5+qpow=29', /qpow=29 is outside 0 … 28/],            // the PoW cap
    ['Z128+cap=5+lb=13', /lb=13 is outside 8 … 12/],                // the prover ceiling
    ['Z128+cap=5+zk=0', /"zk" is not a parameter of family Z128/],   // zero knowledge is not declarable
    ['Z128+cap=5+q=018', /is not <key>=<number>/],
    ['Z128+cap=5+q=20+q=21', /given twice/],
  ] as [string, RegExp][]) assert.throws(() => resolveSet(b, board, name), pattern, name);
  // a declared set is for its family's floor only
  assert.throws(() => resolveSet(b, parseBoard(b, 'private-spend.fixed-proof.bch-2026.100'), 'Z128+cap=4'), /128-bit floor, not 100/);
});
