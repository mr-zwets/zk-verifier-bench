// A local BCHN regtest node for `pnpm stark:node-check` (HARNESS-CHANGES task 15): find the binary,
// start a fresh node, talk to it, build blocks for it, fund coins on it, stop it.
//
// The method is that of the earlier node checks (research/node-check, research/opcost-timing/bchn):
// the node is stock, on regtest, reachable from this machine only, and every block that carries a
// transaction under test is built here, so nothing depends on a wallet. Two things differ:
//
//   - the rig's coins are P2PKH coins of one fixed key, not bare OP_1. A funding transaction is then a
//     standard transaction, so the creation of an entry's coins goes through relay policy too;
//   - the node is a child of this process, in a datadir of its own, and is stopped when the run ends.
//
// The node software is never downloaded or built here. Without a binary the run stops.
import { spawn, spawnSync, type ChildProcess } from 'node:child_process';
import { closeSync, existsSync, mkdirSync, mkdtempSync, openSync, readFileSync, readSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:net';
import { homedir } from 'node:os';
import { join } from 'node:path';
import {
  bigIntToVmNumber, encodeDataPush, encodeTransaction, generateSigningSerializationBch, hash160, hash256, hashTransactionUiOrder,
  lockingBytecodeToCashAddress, secp256k1, sha256,
  type Output, type TransactionCommon,
} from '@bitauth/libauth';
import { bytesToHex, hexToBytes, infrastructure } from './types.js';

// ---------------------------------------------------------------------------------------------
// the binary
// ---------------------------------------------------------------------------------------------

/** Where the earlier node checks keep stock BCHN (research/node-check/node.sh). */
export const DEFAULT_BCHN_BIN = join(homedir(), 'BCH-infra', 'bitcoin-cash-node-29.1.0', 'bin');
export interface BchnBinary { bitcoind: string; version: string }

/**
 * The BCHN daemon: `<BCHN_BIN>/bitcoind`, or the default directory. A missing binary is an
 * `infrastructure` failure. Nothing is fetched.
 */
export function findBchn(binDir: string = process.env.BCHN_BIN || DEFAULT_BCHN_BIN): BchnBinary {
  const bitcoind = join(binDir, 'bitcoind');
  if (!existsSync(bitcoind)) throw infrastructure('benchmark', `no BCHN binary at ${bitcoind}. Install stock Bitcoin Cash Node and set BCHN_BIN to its bin directory. The node check does not download or build node software`);
  const r = spawnSync(bitcoind, ['-version'], { encoding: 'utf8', timeout: 30_000 });
  const version = (r.stdout ?? '').split('\n')[0]!.trim();
  if (r.status !== 0 || !/^Bitcoin Cash Node/.test(version)) throw infrastructure('benchmark', `${bitcoind} -version did not answer as Bitcoin Cash Node (exit ${r.status}): "${version}"`);
  return { bitcoind, version };
}

// ---------------------------------------------------------------------------------------------
// the node
// ---------------------------------------------------------------------------------------------

/**
 * The node's settings. Relay policy is the default one: `acceptnonstdtxn=0` turns on the standardness
 * rules that mainnet has by default and regtest has off, and nothing else of policy is set (fee,
 * dust, size and script limits are the node's defaults). `upgrade12activationheight=0` makes the May
 * 2026 rules hold from the first block of the regtest chain. The script and signature caches are off,
 * so a block is always checked by running its scripts.
 */
export const nodeConf = (rpcPort: number, p2pPort: number): string[] => [
  'regtest=1',
  '[regtest]',
  `rpcport=${rpcPort}`,
  `port=${p2pPort}`,
  'rpcbind=127.0.0.1',
  'rpcallowip=127.0.0.1',
  'listen=0',
  'dnsseed=0',
  'connect=0',
  'disablewallet=1',
  'server=1',
  'upgrade12activationheight=0',
  'acceptnonstdtxn=0',
  'maxscriptcachesize=0',
  'maxsigcachesize=0',
  'par=1',
  'debug=bench',
  'logtimemicros=1',
  'printtoconsole=0',
  'persistmempool=0',
  'rpcservertimeout=3600',
];
/** The lines of `nodeConf` that are not addresses: what a result file records. */
export const NODE_SETTINGS: string[] = nodeConf(0, 0).filter((l) => !/^(rpcport|port|\[regtest\])/.test(l));

const freePort = (): Promise<number> => new Promise((resolve, reject) => {
  const s = createServer();
  s.once('error', reject);
  s.listen(0, '127.0.0.1', () => { const a = s.address(); const port = typeof a === 'object' && a ? a.port : 0; s.close(() => resolve(port)); });
});
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));

export class Rpc {
  private auth = '';
  constructor(private datadir: string, public port: number) {}
  private cookie(): string {
    if (!this.auth) this.auth = 'Basic ' + Buffer.from(readFileSync(join(this.datadir, 'regtest', '.cookie'), 'utf8').trim()).toString('base64');
    return this.auth;
  }
  /** One call. An RPC error is thrown as an Error whose message holds the node's code and text. */
  async call<T = unknown>(method: string, ...params: unknown[]): Promise<T> {
    const r = await fetch(`http://127.0.0.1:${this.port}/`, {
      method: 'POST', headers: { 'content-type': 'application/json', authorization: this.cookie() },
      body: JSON.stringify({ jsonrpc: '1.0', id: 1, method, params }),
    });
    const j = (await r.json()) as { result: T; error: { code: number; message: string } | null };
    if (j.error) throw new RpcError(method, j.error.code, j.error.message);
    return j.result;
  }
  /** The call's result, or the node's error text. */
  async attempt<T = unknown>(method: string, ...params: unknown[]): Promise<{ ok: true; result: T } | { ok: false; error: string }> {
    try { return { ok: true, result: await this.call<T>(method, ...params) }; } catch (e) {
      if (e instanceof RpcError) return { ok: false, error: e.text };
      throw e;
    }
  }
}
export class RpcError extends Error {
  constructor(method: string, public code: number, public text: string) { super(`${method}: ${code} ${text}`); }
}

export interface BchnNode {
  rpc: Rpc;
  datadir: string;
  debugLog: string;
  version: string;
  pid: number;
  /** Stop the node and wait until its process is gone. Safe to call twice. */
  stop(): Promise<void>;
}

/**
 * Start a fresh regtest node in a new directory under `root` and wait until it answers. The node is a
 * child of this process: it is killed if this process ends without calling `stop`.
 */
export async function startNode(bin: BchnBinary, root: string, opts: { keepDatadir?: boolean } = {}): Promise<BchnNode> {
  mkdirSync(root, { recursive: true });
  const datadir = mkdtempSync(join(root, 'bchn-'));
  const rpcPort = await freePort(), p2pPort = await freePort();
  writeFileSync(join(datadir, 'bitcoin.conf'), nodeConf(rpcPort, p2pPort).join('\n') + '\n');
  // scripts are checked on one thread (par=1); the node runs at this process's priority (nice)
  const child: ChildProcess = spawn(bin.bitcoind, [`-datadir=${datadir}`], { stdio: 'ignore' });
  let exited = false;
  const gone = new Promise<void>((resolve) => child.once('exit', () => { exited = true; resolve(); }));
  const kill = () => { if (!exited) child.kill('SIGTERM'); };
  process.once('exit', kill);
  let stopped = false;
  const rpc = new Rpc(datadir, rpcPort);
  const stop = async () => {
    if (stopped) return;
    stopped = true;
    if (!exited) {
      try { await rpc.call('stop'); } catch { kill(); }
      // a node that does not end within a minute is killed; the timer must not keep this process alive
      let timer: NodeJS.Timeout | undefined;
      await Promise.race([gone, new Promise((r) => { timer = setTimeout(r, 60_000); })]);
      clearTimeout(timer);
      if (!exited) { child.kill('SIGKILL'); await gone; }
    }
    process.removeListener('exit', kill);
    if (!opts.keepDatadir) rmSync(datadir, { recursive: true, force: true });
  };
  for (let i = 0; i < 300; i++) {
    if (exited) break;
    try {
      if (existsSync(join(datadir, 'regtest', '.cookie'))) { await rpc.call('getblockcount'); break; }
    } catch { /* still starting */ }
    await sleep(100);
    if (i === 299) { await stop(); throw infrastructure('benchmark', `BCHN did not answer within 30 s (datadir ${datadir})`); }
  }
  if (exited) { stopped = true; process.removeListener('exit', kill); throw infrastructure('benchmark', `BCHN ended while starting (exit ${child.exitCode}); see ${join(datadir, 'regtest', 'debug.log')}`); }
  const info = await rpc.call<{ chain: string; blocks: number }>('getblockchaininfo');
  if (info.chain !== 'regtest' || info.blocks !== 0) { await stop(); throw infrastructure('benchmark', `the node is not a fresh regtest chain (chain ${info.chain}, ${info.blocks} blocks)`); }
  return { rpc, datadir, debugLog: join(datadir, 'regtest', 'debug.log'), version: bin.version, pid: child.pid ?? 0, stop };
}

// ---------------------------------------------------------------------------------------------
// the rig's key and coins
// ---------------------------------------------------------------------------------------------

const utf8 = (s: string) => new TextEncoder().encode(s);
const cat = (...a: Uint8Array[]): Uint8Array => { const o = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let p = 0; for (const x of a) { o.set(x, p); p += x.length; } return o; };
const u32le = (n: number) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; };
const varint = (n: number) => (n < 0xfd ? Uint8Array.of(n) : n <= 0xffff ? Uint8Array.of(0xfd, n & 0xff, n >> 8) : cat(Uint8Array.of(0xfe), u32le(n)));
const rev = (b: Uint8Array) => Uint8Array.from(b).reverse();

/** The one key of the rig. It guards regtest coins of this run only. */
export const RIG_KEY = sha256.hash(utf8('verifier.cash stark node-check: rig key v1'));
const RIG_PUBKEY = (() => { const p = secp256k1.derivePublicKeyCompressed(RIG_KEY); if (typeof p === 'string') throw new Error(p); return p; })();
export const RIG_LOCKING = cat(Uint8Array.of(0x76, 0xa9, 0x14), hash160(RIG_PUBKEY), Uint8Array.of(0x88, 0xac));
const SIGHASH_ALL_FORKID = 0x41;

/** Sign every input of `tx` that spends a coin of the rig (P2PKH of `RIG_KEY`, Schnorr, ALL|FORKID). */
export function signRigInputs(tx: TransactionCommon, sourceOutputs: Output[]): TransactionCommon {
  const inputs = tx.inputs.map((input, i) => {
    const digest = hash256(generateSigningSerializationBch({ inputIndex: i, sourceOutputs, transaction: tx }, { coveredBytecode: RIG_LOCKING, signingSerializationType: Uint8Array.of(SIGHASH_ALL_FORKID) }));
    const sig = secp256k1.signMessageHashSchnorr(RIG_KEY, digest);
    if (typeof sig === 'string') throw new Error(sig);
    return { ...input, unlockingBytecode: cat(encodeDataPush(cat(sig, Uint8Array.of(SIGHASH_ALL_FORKID))), encodeDataPush(RIG_PUBKEY)) };
  });
  return { ...tx, inputs };
}

const COINBASE_TAG = utf8('stark-node-check');
const scriptNum = (n: number) => (n === 0 ? Uint8Array.of(0) : n <= 16 ? Uint8Array.of(0x50 + n) : encodeDataPush(bigIntToVmNumber(BigInt(n))));
const subsidy = (h: number): bigint => { const halvings = Math.floor(h / 150); return halvings >= 64 ? 0n : 5_000_000_000n >> BigInt(halvings); };
/** The coinbase of the rig's block at height `h`: it pays the subsidy to the rig's key. It does not
 * depend on the time or the parent, so its id is known before the node starts. */
export function rigCoinbase(h: number): Uint8Array {
  return encodeTransaction({
    version: 2, locktime: 0,
    inputs: [{ outpointTransactionHash: new Uint8Array(32), outpointIndex: 0xffffffff, sequenceNumber: 0xffffffff, unlockingBytecode: cat(scriptNum(h), encodeDataPush(COINBASE_TAG)) }],
    outputs: [{ lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h) }],
  });
}
/**
 * The token category of the rig, as libauth writes a category: the id of the coinbase of block 1,
 * whose output 0 the genesis transaction spends. Fixed for every run of this rig.
 */
export const RIG_CATEGORY: Uint8Array = hashTransactionUiOrder(rigCoinbase(1));
export const RIG_CATEGORY_HEX = bytesToHex(RIG_CATEGORY);
/** Fungible supply of the rig's category: every statement token is cut from it. */
const RIG_SUPPLY = 1n << 62n;

const merkleRoot = (ids: Uint8Array[]): Uint8Array => {
  let level = ids;
  while (level.length > 1) {
    const next: Uint8Array[] = [];
    for (let i = 0; i < level.length; i += 2) next.push(hash256(cat(level[i]!, level[i + 1] ?? level[i]!)));
    level = next;
  }
  return level[0]!;
};
const cmp = (a: Uint8Array, b: Uint8Array) => Buffer.compare(a, b);

export interface Block { hex: string; hashUi: string; height: number; time: number; bytes: number; txids: string[] }
export interface Coin { txid: Uint8Array; vout: number; output: Output }
export interface Funded { raw: Uint8Array; txid: Uint8Array; txidHex: string; bytes: number; feeSats: bigint }
/** A token the rig cannot make: a category that is not the rig's. Such a case cannot be put on a node. */
export class NotReplayable extends Error {}

/**
 * The rig's view of the chain: the tip, a coin to pay from, and the faucet coin that holds the minting
 * NFT and the fungible supply of `RIG_CATEGORY`.
 */
export class Rig {
  private tip = new Uint8Array(32); // as a block header holds it
  height = 0;
  private time = 0;
  private bits = 0x207fffff;
  private wallet: Coin | null = null;
  private faucet: Coin | null = null;
  private logPos = 0;
  constructor(public node: BchnNode) {}
  get rpc(): Rpc { return this.node.rpc; }

  /** Read the tip from the node (after a block the node built itself). */
  async sync(): Promise<void> {
    const info = await this.rpc.call<{ blocks: number; bestblockhash: string }>('getblockchaininfo');
    const hdr = await this.rpc.call<{ time: number; bits: string }>('getblockheader', info.bestblockhash);
    this.height = info.blocks;
    this.tip = rev(hexToBytes(info.bestblockhash));
    this.time = Math.max(hdr.time, this.time);
    this.bits = parseInt(hdr.bits, 16);
  }

  /** A block on the tip with the rig's coinbase and `txs` (in canonical order). Not sent. */
  buildBlock(txs: Uint8Array[]): Block {
    const height = this.height + 1;
    const cb = rigCoinbase(height);
    const sorted = txs.map((raw) => ({ raw, id: hash256(raw) })).sort((a, b) => cmp(rev(a.id), rev(b.id)));
    const root = merkleRoot([hash256(cb), ...sorted.map((t) => t.id)]);
    const time = Math.max(this.time + 1, Math.floor(Date.now() / 1000) - 3600);
    const target = BigInt(this.bits & 0xffffff) << BigInt(8 * ((this.bits >>> 24) - 3));
    let header: Uint8Array, hash: Uint8Array;
    for (let nonce = 0; ; nonce++) {
      header = cat(u32le(0x20000000), this.tip, root, u32le(time), u32le(this.bits), u32le(nonce));
      hash = hash256(header);
      if (BigInt('0x' + bytesToHex(rev(hash))) <= target) break;
    }
    const body = cat(header, varint(1 + sorted.length), cb, ...sorted.map((t) => t.raw));
    return { hex: bytesToHex(body), hashUi: bytesToHex(rev(hash)), height, time, bytes: body.length, txids: sorted.map((t) => bytesToHex(rev(t.id))) };
  }
  /** `submitblock`. Accepted means the node's tip is this block afterwards. */
  async submit(block: Block): Promise<{ accepted: boolean; reason: string | null }> {
    const r = await this.rpc.attempt<string | null>('submitblock', block.hex);
    const best = await this.rpc.call<string>('getbestblockhash');
    const accepted = best === block.hashUi;
    if (accepted) { this.tip = rev(hexToBytes(block.hashUi)); this.height = block.height; this.time = block.time; }
    return { accepted, reason: r.ok ? r.result : r.error };
  }
  async mine(txs: Uint8Array[] = []): Promise<Block> {
    const b = this.buildBlock(txs);
    const s = await this.submit(b);
    if (!s.accepted) throw infrastructure('benchmark', `the node refused a block of the rig at height ${b.height}: ${s.reason}`);
    return b;
  }
  /** Let the node build and mine one block from its own mempool. Returns the ids of its transactions. */
  async generate(): Promise<{ hash: string; txids: string[] }> {
    const address = lockingBytecodeToCashAddress({ bytecode: RIG_LOCKING, prefix: 'bchreg' });
    if (typeof address === 'string') throw infrastructure('benchmark', `no address for the rig's key: ${address}`);
    const [hash] = await this.rpc.call<string[]>('generatetoaddress', 1, address.address);
    const block = await this.rpc.call<{ tx: string[] }>('getblock', hash, 1);
    await this.sync();
    return { hash: hash!, txids: block.tx };
  }

  /**
   * The first blocks: enough for the coinbases of blocks 1 and 2 to be spendable, then the token
   * genesis. Coinbase 1 becomes the faucet coin (minting NFT and the fungible supply of
   * `RIG_CATEGORY`), coinbase 2 the coin the rig pays from.
   */
  async init(): Promise<void> {
    await this.sync();
    if (this.height !== 0) throw infrastructure('benchmark', 'the rig needs a fresh chain');
    for (let i = 0; i < 102; i++) await this.mine();
    const cb = (h: number): Coin => ({ txid: hashTransactionUiOrder(rigCoinbase(h)), vout: 0, output: { lockingBytecode: RIG_LOCKING, valueSatoshis: subsidy(h) } });
    const source = cb(1);
    const token: NonNullable<Output['token']> = { category: RIG_CATEGORY, amount: RIG_SUPPLY, nft: { capability: 'minting', commitment: new Uint8Array(0) } };
    const out: Output = { lockingBytecode: RIG_LOCKING, valueSatoshis: source.output.valueSatoshis - 10_000n, token };
    const tx = signRigInputs({ version: 2, locktime: 0, inputs: [{ outpointTransactionHash: source.txid, outpointIndex: 0, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) }], outputs: [out] }, [source.output]);
    const raw = encodeTransaction(tx);
    await this.mine([raw]);
    this.faucet = { txid: hashTransactionUiOrder(raw), vout: 0, output: out };
    this.wallet = cb(2);
  }

  /**
   * A transaction of the rig that creates `outputs` at the given positions and nothing before them:
   * `outputs[i]` is output `first + i`; with `first` = 1, output 0 is the rig's change. Tokens of
   * `RIG_CATEGORY` are cut from the faucet coin. The fee is 2 sat/B. The transaction is signed and
   * standard; it is not sent. The rig's coins move to its change outputs at once, so the caller must
   * get the transaction mined (or into the mempool) before the next one is built.
   */
  fundingTx(outputs: Output[], first: 0 | 1 = 0): Funded {
    if (!this.wallet || !this.faucet) throw infrastructure('benchmark', 'the rig is not initialised');
    for (const o of outputs) if (o.token && cmp(o.token.category, RIG_CATEGORY) !== 0) throw new NotReplayable(`a token of category ${bytesToHex(o.token.category)}: only the rig's category ${RIG_CATEGORY_HEX} exists on the node`);
    const tokens = outputs.some((o) => o.token);
    const spent = [this.wallet, ...(tokens ? [this.faucet] : [])];
    const cut = outputs.reduce((a, o) => a + (o.token?.amount ?? 0n), 0n);
    const faucetBack: Output | null = tokens ? { ...this.faucet.output, token: { ...this.faucet.output.token!, amount: this.faucet.output.token!.amount - cut } } : null;
    if (faucetBack && faucetBack.token!.amount < 0n) throw infrastructure('benchmark', 'the rig\'s token supply is used up');
    const need = outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
    const build = (fee: bigint) => {
      const change: Output = { lockingBytecode: RIG_LOCKING, valueSatoshis: this.wallet!.output.valueSatoshis - need - fee };
      if (change.valueSatoshis < 100_000n) throw infrastructure('benchmark', 'the rig\'s coin is used up');
      const outs = first === 0 ? [...outputs, change, ...(faucetBack ? [faucetBack] : [])] : [change, ...outputs, ...(faucetBack ? [faucetBack] : [])];
      const tx = signRigInputs({ version: 2, locktime: 0, inputs: spent.map((c) => ({ outpointTransactionHash: c.txid, outpointIndex: c.vout, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) })), outputs: outs }, spent.map((c) => c.output));
      return { tx, raw: encodeTransaction(tx), change, changeIndex: first === 0 ? outputs.length : 0, faucetIndex: outs.length - 1 };
    };
    const size = build(0n).raw.length;
    const feeSats = BigInt(2 * size);
    const b = build(feeSats);
    if (b.raw.length !== size) throw infrastructure('benchmark', 'a funding transaction changed its size when the fee was set');
    const txid = hashTransactionUiOrder(b.raw);
    this.wallet = { txid, vout: b.changeIndex, output: b.change };
    if (faucetBack) this.faucet = { txid, vout: b.faucetIndex, output: faucetBack };
    return { raw: b.raw, txid, txidHex: bytesToHex(txid), bytes: size, feeSats };
  }

  /**
   * A signed, otherwise standard transaction of the rig that creates `output`. The rig's coins do not
   * move: it is for `testmempoolaccept` only and must never be sent.
   */
  probeTx(output: Output): Uint8Array {
    const wallet = this.wallet, faucet = this.faucet;
    try { return this.fundingTx([output]).raw; } finally { this.wallet = wallet; this.faucet = faucet; }
  }

  // ---- the node's own timing line (debug=bench): "- Verify N txins: X ms"
  markLog(): void { this.logPos = statSync(this.node.debugLog).size; }
  /** Script-check time of the last block the node validated since `markLog`, when it had `txins` inputs. */
  verifyMs(txins: number): number | null {
    const size = statSync(this.node.debugLog).size;
    const fd = openSync(this.node.debugLog, 'r');
    const buf = Buffer.alloc(size - this.logPos);
    readSync(fd, buf, 0, buf.length, this.logPos);
    closeSync(fd);
    this.logPos = size;
    const hits = [...buf.toString('utf8').matchAll(/- Verify (\d+) txins: ([\d.]+)ms/g)].filter((m) => Number(m[1]) === txins);
    return hits.length ? Number(hits[hits.length - 1]![2]) : null;
  }
}
