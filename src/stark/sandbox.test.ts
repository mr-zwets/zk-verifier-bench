// Encoder sandbox (HARNESS-CHANGES task 5): every rule-breaking fixture fails as `candidate`, a
// sandbox that does not start fails as `infrastructure`. Each case runs in both modes: `strict`
// (bubblewrap + Node's permission model) and `weak` (the permission model alone). Strict cases are
// skipped, with a message, on a machine without a working bubblewrap.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createServer, type Server } from 'node:net';
import { after, before, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { realpathSync } from 'node:fs';
import { bwrapArgs, encodeChecked, expectEncodings, runEncoder, type SandboxMode, type SandboxOptions } from './sandbox.js';
import { loadBenchmark, StarkFailure, type EncodeRequest } from './types.js';

const fixture = (name: string) => fileURLToPath(new URL(`./fixtures/sandbox/${name}`, import.meta.url));
const limits = loadBenchmark().limits.encoder;
const bwrapWorks = spawnSync('bwrap', ['--unshare-all', '--ro-bind', '/', '/', 'true']).status === 0;

// a listener of this test: the socket fixtures try to reach it, and must not
let server: Server;
let port = 0;
let connections = 0;
before(async () => {
  server = createServer((s) => { connections += 1; s.destroy(); });
  await new Promise<void>((resolve) => server.listen(0, '127.0.0.1', resolve));
  port = (server.address() as { port: number }).port;
});
after(() => new Promise<void>((resolve) => server.close(() => resolve())));

const request = (publicValues: string[] = ['1', '2']): EncodeRequest => ({
  proofHex: 'c0ffee',
  publicValues,
  outputs: [{ lockingBytecode: '6a', valueSatoshis: '1000' }],
});

async function failure(p: Promise<unknown>): Promise<StarkFailure> {
  try {
    await p;
  } catch (e) {
    assert.ok(e instanceof StarkFailure, `expected a StarkFailure, got ${e}`);
    return e;
  }
  assert.fail('expected a failure, the call succeeded');
}

for (const mode of ['strict', 'weak'] as SandboxMode[]) {
  const skip = mode === 'strict' && !bwrapWorks ? 'bubblewrap is not usable on this machine' : false;
  const opts = (over: Partial<SandboxOptions['limits']> = {}): SandboxOptions => ({ mode, limits: { ...limits, ...over } });
  const candidateCase = (name: string, pattern: RegExp, run: () => Promise<unknown>) =>
    test(`${mode}: ${name} fails as candidate`, { skip }, async () => {
      const f = await failure(run());
      assert.equal(f.failClass, 'candidate', f.message);
      assert.equal(f.gate, 'encoder');
      assert.match(f.message, pattern);
    });

  test(`${mode}: a well-behaved encoder passes the purity check`, { skip }, async () => {
    const run = await encodeChecked(fixture('ok'), [request(), request(['7'])], opts());
    assert.equal(run.isolation, mode === 'strict' ? 'bwrap+node-permission' : 'node-permission');
    const [a, b] = expectEncodings(run.outcomes);
    assert.deepEqual(a, { txs: [{ unlockings: ['c0ffee', '0201'] }] });
    assert.deepEqual(b, { txs: [{ unlockings: ['c0ffee', '0101'] }] });
  });

  candidateCase('opening a socket', /network/, async () => {
    const before = connections;
    try {
      await runEncoder(fixture('socket'), [request([String(port)])], opts());
    } finally {
      assert.equal(connections, before, 'the encoder reached the listener');
    }
  });
  candidateCase('opening a socket and hiding the error', /network/, async () => {
    const before = connections;
    try {
      await runEncoder(fixture('socket-caught'), [request([String(port)])], opts());
    } finally {
      assert.equal(connections, before, 'the encoder reached the listener');
    }
  });
  candidateCase('opening a socket after replacing fs.writeSync and JSON serialization to hide it', /network/, async () => {
    const before = connections;
    try {
      await runEncoder(fixture('socket-hidden'), [request([String(port)])], opts());
    } finally {
      assert.equal(connections, before, 'the encoder reached the listener');
    }
  });
  candidateCase('opening a socket after replacing postMessage of the worker port to hide it', /network/, async () => {
    const before = connections;
    try {
      await runEncoder(fixture('socket-hidden-port'), [request([String(port)])], opts());
    } finally {
      assert.equal(connections, before, 'the encoder reached the listener');
    }
  });
  test(`${mode}: a violation with a long argument is reported in one short line`, { skip }, async () => {
    const f = await failure(runEncoder(fixture('violation-long'), [request()], opts()));
    assert.equal(f.failClass, 'candidate', f.message);
    assert.match(f.message, /child process \(execSync /);
    // 500 characters of detail at most (sandbox-child.mjs ONE_WRITE), plus the words around it
    assert.ok(f.message.length < 700, `message of ${f.message.length} characters`);
  });
  candidateCase('reading outside the entry directory', /denied permission \(FileSystemRead\)/, () => runEncoder(fixture('read-outside'), [request()], opts()));
  candidateCase('reading outside the entry directory while loading', /denied permission \(FileSystemRead\)/, () => runEncoder(fixture('read-outside-at-load'), [request()], opts()));
  candidateCase('spawning a process', /child process/, () => runEncoder(fixture('spawn'), [request()], opts()));
  // Node's permission model allows worker threads here (the sandbox child runs entry code on one), so
  // only the guard of sandbox-child.mjs reports this
  candidateCase('starting a worker thread and hiding the error', /worker thread/, () => runEncoder(fixture('worker'), [request()], opts()));
  candidateCase('a different answer on the second call', /not a pure function.*second call/, () => encodeChecked(fixture('counter'), [request()], opts()));
  candidateCase('Math.random', /not a pure function/, () => encodeChecked(fixture('random'), [request()], opts()));
  candidateCase('a clock-dependent answer', /not a pure function.*second process/, () => encodeChecked(fixture('clock'), [request()], opts()));
  candidateCase('a call that never returns', /took more than 400 ms/, () => runEncoder(fixture('loop'), [request()], opts({ perCallMs: 400 })));
  candidateCase('running out of heap', /out of memory|resident memory/, () => runEncoder(fixture('heap'), [request()], opts({ memoryMb: 64 })));
  candidateCase('memory outside the heap', /resident memory above/, () => runEncoder(fixture('rss'), [request()], opts({ memoryMb: 64 })));
  candidateCase('ending the process', /ended during call 0/, () => runEncoder(fixture('exit'), [request()], opts()));
  candidateCase('no encode export', /does not export a function named "encode"/, () => runEncoder(fixture('no-export'), [request()], opts()));
  candidateCase('a missing encode.mjs', /could not be loaded/, () => runEncoder(fixture(''), [request()], opts()));

  test(`${mode}: a refusal and a malformed answer are per-request outcomes`, { skip }, async () => {
    const refused = await runEncoder(fixture('throws'), [request()], opts());
    assert.deepEqual(refused.outcomes, [{ ok: false, error: 'this encoder refuses every proof' }]);
    const bad = await runEncoder(fixture('bad-output'), [request()], opts());
    assert.equal(bad.outcomes[0]!.ok, false);
    // for an honest run both are candidate failures
    for (const run of [refused, bad]) {
      assert.throws(() => expectEncodings(run.outcomes), (e: unknown) => e instanceof StarkFailure && e.failClass === 'candidate' && e.gate === 'encoder');
    }
  });

  test(`${mode}: a sandbox that does not start is an infrastructure failure`, { skip }, async () => {
    // the Node binary is replaced by a program that exits at once: no entry code has run
    const f = await failure(runEncoder(fixture('ok'), [request()], { ...opts(), nodePath: '/usr/bin/false' }));
    assert.equal(f.failClass, 'infrastructure', f.message);
    assert.match(f.message, /did not start/);
    const g = await failure(runEncoder(fixture('ok'), [request()], { ...opts(), nodePath: '/nonexistent/node' }));
    assert.equal(g.failClass, 'infrastructure', g.message);
  });
}

test('strict: a missing bubblewrap is an infrastructure failure, with the way out named', async () => {
  const f = await failure(runEncoder(fixture('ok'), [request()], { mode: 'strict', limits, bwrapPath: '/nonexistent/bwrap' }));
  assert.equal(f.failClass, 'infrastructure');
  assert.match(f.message, /bubblewrap .* not found.*STARK_SANDBOX=weak/);
});

test('strict: a bubblewrap that fails is an infrastructure failure', async () => {
  const f = await failure(runEncoder(fixture('ok'), [request()], { mode: 'strict', limits, bwrapPath: '/usr/bin/false' }));
  assert.equal(f.failClass, 'infrastructure');
  assert.match(f.message, /did not start/);
});

test('strict: the encoder sees the host name "sandbox", not the machine\'s', { skip: bwrapWorks ? false : 'bubblewrap is not usable on this machine' }, async () => {
  const run = await runEncoder(fixture('hostname'), [request()], { mode: 'strict', limits });
  assert.deepEqual(run.outcomes, [{ ok: false, error: 'host sandbox' }]);
});

test('strict: the network namespace blocks a connection without any in-process guard', { skip: bwrapWorks ? false : 'bubblewrap is not usable on this machine' }, () => {
  // plain Node inside the same bubblewrap setup: no permission model, no guards of sandbox-child.mjs
  const before = connections;
  const script = `require('node:net').connect(${port}, '127.0.0.1').on('connect', () => console.log('CONNECTED')).on('error', (e) => console.log('ERROR ' + e.code));`;
  const r = spawnSync('bwrap', [...bwrapArgs(realpathSync(process.execPath), fixture('ok')), '/node', '-e', script], { encoding: 'utf8' });
  assert.match(r.stdout, /^ERROR E/, r.stdout + r.stderr);
  assert.equal(connections, before);
});
