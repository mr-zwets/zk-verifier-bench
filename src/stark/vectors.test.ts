// Vector schema and the CTX binding.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { bigIntToVmNumber, encodeDataPush, flattenBinArray } from '@bitauth/libauth';
import { createRealVm } from '../harness/vm.js';
import { outputFromJson } from './run.js';
import { SchemaError, StarkFailure, type OutputJson } from './types.js';
import { ctxHash, ctxLanes, ctxSerialization, defectBase, loadVector, validateDefects, validateVector } from './vectors.js';

const file = (n: number) => fileURLToPath(new URL(`./fixtures/layout-a/vectors/m1-s7-${n}-Z128_cap5.json`, import.meta.url));
const raw = (): any => JSON.parse(readFileSync(file(0), 'utf8'));

test('the three S7 fixture vectors validate', () => {
  for (const n of [0, 1, 2]) {
    const v = loadVector(file(n));
    assert.equal(v.statement, 'private-spend/M1');
    assert.equal(v.set, 'Z128+cap=5');
    assert.equal(v.index, n);
    assert.equal(v.publicValues.length, 12);
    assert.equal(ctxHash(v.outputs), v.ctx);
    assert.deepEqual(ctxLanes(v.ctx).map(String), v.publicValues.slice(8));
    assert.equal(v.sections.reduce((a, s) => a + s.len, 0), v.proofHex.length / 2);
  }
});

test('a defects file: the schema, and what is refused', () => {
  const pkg = fileURLToPath(new URL('../../stark/statements/private-spend/vectors/Z128+cap=5/defects.json', import.meta.url));
  const good = (): any => JSON.parse(readFileSync(pkg, 'utf8'));
  const d = validateDefects(good());
  assert.equal(d.defects.length, 8);
  assert.deepEqual([...new Set(d.defects.map((p) => defectBase(p.kind)))], ['witness', 'pow-batch', 'pow-commit', 'pow-query', 'fold', 'deep']);
  const cases: [string, (x: any) => void, RegExp][] = [
    ['another schema', (x) => { x.schema = 'stark-vector-v1'; }, /stark-defects-v1/],
    ['an unknown kind', (x) => { x.defects[0].kind = 'forgery'; }, /unknown kind/],
    ['a kind twice', (x) => { x.defects[1].kind = x.defects[0].kind; }, /twice/],
    ['a proof byte changed', (x) => { x.defects[2].proofHex = (x.defects[2].proofHex[0] === '0' ? '1' : '0') + x.defects[2].proofHex.slice(1); }, /proofSha256/],
    ['no proof', (x) => { x.defects = []; }, /holds no proof/],
    ['another output', (x) => { x.outputs[0].valueSatoshis = '1'; }, /ctx/],
    ['an unknown key', (x) => { x.defects[0].accept = true; }, /unknown key/],
    ['a missing reason', (x) => { delete x.defects[0].rejectedBy; }, /rejectedBy/],
  ];
  for (const [name, change, pattern] of cases) {
    const x = good();
    change(x);
    assert.throws(() => validateDefects(x), pattern, name);
  }
});

test('a vector that does not hold together is refused', () => {
  const cases: [string, (x: any) => void, RegExp][] = [
    ['another output value', (x) => { x.outputs[0].valueSatoshis = '900001'; }, /ctx/],
    ['another recipient', (x) => { x.outputs[0].lockingBytecode = x.outputs[0].lockingBytecode.replace(/^76/, '77'); }, /ctx/],
    ['an added output', (x) => { x.outputs.push({ lockingBytecode: '6a', valueSatoshis: '0' }); }, /ctx/],
    ['CTX lane changed', (x) => { x.publicValues[8] = String(BigInt(x.publicValues[8]) + 1n); }, /CTX lane/],
    ['proof byte changed', (x) => { x.proofHex = (x.proofHex[0] === '0' ? '1' : '0') + x.proofHex.slice(1); }, /proofSha256/],
    ['section gap', (x) => { x.sections[3].at += 1; }, /previous section ends/],
    ['sections short of the proof', (x) => { x.sections.pop(); }, /cover/],
    ['unknown unit', (x) => { x.sections[0].unit = 'word'; }, /expected one of/],
    ['11 public values', (x) => { x.publicValues.pop(); }, /12 public values/],
    ['a public value above 64 bits', (x) => { x.publicValues[0] = (1n << 64n).toString(); }, /larger than/],
    ['unknown key', (x) => { x.tampered = false; }, /unknown key/],
  ];
  for (const [name, mutate, pattern] of cases) {
    const x = raw();
    mutate(x);
    assert.throws(() => validateVector(x), (e: unknown) => e instanceof SchemaError && pattern.test(e.message), name);
  }
  assert.throws(() => loadVector('/nonexistent/vector.json'), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure');
});

// The CTX serialization must hold exactly what Script reads from an output by introspection. This runs
// the introspection opcodes on the VM for a token output and compares them with the serialized fields.
test('CTX serialization fields equal what the VM pushes for a token output', () => {
  const outputs: OutputJson[] = [
    { lockingBytecode: '76a914' + '11'.repeat(20) + '88ac', valueSatoshis: '900000' },
    { lockingBytecode: 'aa20' + '22'.repeat(32) + '87', valueSatoshis: '1000', token: { category: '0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20', capability: 'minting', commitment: 'beef01', amount: '123456789' } },
    { lockingBytecode: '6a', valueSatoshis: '0', token: { category: 'ff'.repeat(32), amount: '7' } },
  ];
  const ser = Buffer.from(ctxSerialization(outputs));
  assert.equal(ser.readUInt32LE(0), 3);
  let at = 4;
  const push = (b: Uint8Array) => encodeDataPush(b);
  const num = (n: number | bigint) => encodeDataPush(bigIntToVmNumber(BigInt(n)));
  const OP = { EQUALVERIFY: 0x88, NUMEQUALVERIFY: 0x9d, OUTPUTVALUE: 0xcc, OUTPUTBYTECODE: 0xcd, OUTPUTTOKENCATEGORY: 0xd1, OUTPUTTOKENCOMMITMENT: 0xd2, OUTPUTTOKENAMOUNT: 0xd3, TRUE: 0x51 };
  const script: Uint8Array[] = [];
  outputs.forEach((_, i) => {
    const value = ser.readBigUInt64LE(at); at += 8;
    const catLen = ser[at]!; at += 1;
    const category = ser.subarray(at, at + catLen); at += catLen;
    const comLen = ser.readUInt16LE(at); at += 2;
    const commitment = ser.subarray(at, at + comLen); at += comLen;
    const amount = ser.readBigUInt64LE(at); at += 8;
    const lockLen = ser.readUInt32LE(at); at += 4;
    const locking = ser.subarray(at, at + lockLen); at += lockLen;
    script.push(
      num(i), Uint8Array.of(OP.OUTPUTVALUE), num(value), Uint8Array.of(OP.NUMEQUALVERIFY),
      num(i), Uint8Array.of(OP.OUTPUTTOKENCATEGORY), push(category), Uint8Array.of(OP.EQUALVERIFY),
      num(i), Uint8Array.of(OP.OUTPUTTOKENCOMMITMENT), push(commitment), Uint8Array.of(OP.EQUALVERIFY),
      num(i), Uint8Array.of(OP.OUTPUTTOKENAMOUNT), num(amount), Uint8Array.of(OP.NUMEQUALVERIFY),
      num(i), Uint8Array.of(OP.OUTPUTBYTECODE), push(locking), Uint8Array.of(OP.EQUALVERIFY),
    );
  });
  assert.equal(at, ser.length);
  script.push(Uint8Array.of(OP.TRUE));
  const lockingBytecode = flattenBinArray(script);
  const vm = createRealVm();
  const state = vm.evaluate({
    inputIndex: 0,
    sourceOutputs: [{ lockingBytecode, valueSatoshis: 1_000_000n }],
    transaction: { version: 2, locktime: 0, inputs: [{ outpointTransactionHash: new Uint8Array(32), outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) }], outputs: outputs.map(outputFromJson) },
  });
  assert.equal(vm.stateSuccess(state), true, String(state.error));
});
