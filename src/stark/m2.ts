// Hash-only Private-Spend statement M2 (private-spend-blake3/M2):
// 100% unmodified 64-byte single-chunk BLAKE3 depth-20 Merkle membership + note commitment + nullifier,
// bound to BCH-2026 transaction outputs via SHA-256 CTX. Zero Poseidon2 / zero algebraic hashes anywhere.
// Normative text: stark/statements/private-spend-blake3/SPEC.md.
import { createHash } from 'node:crypto';
import { bytes32ToU64Lanes } from './g1.js';
import { deriveStatement, PROFILE_NAMES, PROFILE_OUTPUT_BYTES, type StatementSpec } from './statements.js';
import { ctxHash, ctxLanes } from './vectors.js';

export const PRIVATE_SPEND_BLAKE3 = 'private-spend-blake3/M2';
export const M2_PUBLIC_SEED_DOMAIN = 'verifier.cash/stark/private-spend-blake3/public/v1';
export const M2_TREE_SEED_DOMAIN = 'verifier.cash/stark/private-spend-blake3/tree/v1';

export const M2_NOTE_COUNT = 1024;
export const M2_TREE_DEPTH = 20;
export const M2_SUBTREE_DEPTH = 10; // top 10 bits = note index i (0..1023), bottom 10 bits = low_i (0..1023)
export const M2_PUBLIC_VALUES = 12; // ROOT[4 x u64le] || NF[4 x u64le] || CTX[4 x u56le]

// Official unmodified BLAKE3 constants
export const BLAKE3_IV: readonly number[] = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8] as const;

export const BLAKE3_FLAG_CHUNK_START = 1;
export const BLAKE3_FLAG_CHUNK_END = 2;
export const BLAKE3_FLAG_ROOT = 8;
export const BLAKE3_FLAG_DERIVE_KEY_CONTEXT = 32;
export const BLAKE3_FLAG_DERIVE_KEY_MATERIAL = 64;

/** Single-chunk 64-byte BLAKE3 compression flags per M2 domain. */
export const M2_FLAGS_COMMIT = BLAKE3_FLAG_CHUNK_START | BLAKE3_FLAG_CHUNK_END | BLAKE3_FLAG_ROOT | BLAKE3_FLAG_DERIVE_KEY_CONTEXT;   // 0x2B
export const M2_FLAGS_NULLIFIER = BLAKE3_FLAG_CHUNK_START | BLAKE3_FLAG_CHUNK_END | BLAKE3_FLAG_ROOT | BLAKE3_FLAG_DERIVE_KEY_MATERIAL; // 0x4B
export const M2_FLAGS_NODE = BLAKE3_FLAG_CHUNK_START | BLAKE3_FLAG_CHUNK_END | BLAKE3_FLAG_ROOT;                                        // 0x0B

const sha256 = (...parts: (Uint8Array | string)[]): Buffer => {
  const h = createHash('sha256');
  for (const p of parts) h.update(typeof p === 'string' ? Buffer.from(p, 'ascii') : p);
  return h.digest();
};
const u32le = (v: number): Buffer => { const b = Buffer.alloc(4); b.writeUInt32LE(v >>> 0); return b; };
const rotr32 = (x: number, n: number): number => ((x >>> n) | (x << (32 - n))) >>> 0;

function gFunc(v: Uint32Array, a: number, b: number, c: number, d: number, mx: number, my: number): void {
  v[a] = (v[a]! + v[b]! + mx) >>> 0;
  v[d] = rotr32((v[d]! ^ v[a]!) >>> 0, 16);
  v[c] = (v[c]! + v[d]!) >>> 0;
  v[b] = rotr32((v[b]! ^ v[c]!) >>> 0, 12);
  v[a] = (v[a]! + v[b]! + my) >>> 0;
  v[d] = rotr32((v[d]! ^ v[a]!) >>> 0, 8);
  v[c] = (v[c]! + v[d]!) >>> 0;
  v[b] = rotr32((v[b]! ^ v[c]!) >>> 0, 7);
}

/**
 * Unmodified official BLAKE3 compression function (returns the 8 u32le output words = 32 bytes).
 */
export function blake3Compress(
  cv: ArrayLike<number>,
  blockWords: ArrayLike<number>,
  counter = 0n,
  blockLen = 64,
  flags = M2_FLAGS_NODE,
): Uint32Array {
  const v = new Uint32Array(16);
  for (let i = 0; i < 8; i++) v[i] = cv[i]! >>> 0;
  for (let i = 0; i < 4; i++) v[8 + i] = BLAKE3_IV[i]! >>> 0;
  v[12] = Number(counter & 0xffff_ffffn) >>> 0;
  v[13] = Number((counter >> 32n) & 0xffff_ffffn) >>> 0;
  v[14] = blockLen >>> 0;
  v[15] = flags >>> 0;

  let m = Uint32Array.from(blockWords, (w) => w >>> 0);
  for (let r = 0; r < 7; r++) {
    gFunc(v, 0, 4, 8, 12, m[0]!, m[1]!);
    gFunc(v, 1, 5, 9, 13, m[2]!, m[3]!);
    gFunc(v, 2, 6, 10, 14, m[4]!, m[5]!);
    gFunc(v, 3, 7, 11, 15, m[6]!, m[7]!);
    gFunc(v, 0, 5, 10, 15, m[8]!, m[9]!);
    gFunc(v, 1, 6, 11, 12, m[10]!, m[11]!);
    gFunc(v, 2, 7, 8, 13, m[12]!, m[13]!);
    gFunc(v, 3, 4, 9, 14, m[14]!, m[15]!);
    if (r < 6) {
      const next = new Uint32Array(16);
      for (let i = 0; i < 16; i++) next[i] = m[MSG_PERM[i]!]!;
      m = next;
    }
  }
  const out = new Uint32Array(8);
  for (let i = 0; i < 8; i++) out[i] = (v[i]! ^ v[i + 8]!) >>> 0;
  return out;
}

export function bytes32ToWords(b: Uint8Array): Uint32Array {
  if (b.length !== 32) throw new RangeError(`expected 32 bytes, got ${b.length}`);
  const dv = new DataView(b.buffer, b.byteOffset, 32);
  const out = new Uint32Array(8);
  for (let i = 0; i < 8; i++) out[i] = dv.getUint32(4 * i, true);
  return out;
}

export function wordsToBytes32(w: Uint32Array | readonly number[]): Uint8Array {
  if (w.length !== 8) throw new RangeError(`expected 8 u32 words, got ${w.length}`);
  const out = new Uint8Array(32);
  const dv = new DataView(out.buffer);
  for (let i = 0; i < 8; i++) dv.setUint32(4 * i, w[i]! >>> 0, true);
  return out;
}

export function wordsToU64Lanes(w: Uint32Array | readonly number[]): [string, string, string, string] {
  return bytes32ToU64Lanes(wordsToBytes32(w));
}

function blake3Pair(left: Uint32Array, right: Uint32Array, flags: number): Uint32Array {
  const blk = new Uint32Array(16);
  blk.set(left, 0);
  blk.set(right, 8);
  return blake3Compress(BLAKE3_IV, blk, 0n, 64, flags);
}

export interface M2Note {
  note: number;
  leafIndex: number;
  sk: Uint32Array;
  noteRand: Uint32Array;
  cm: Uint32Array;
  nf: Uint32Array;
  nfHex: string;
  nfLanes: [string, string, string, string];
}

export interface M2Tree {
  tree: number;
  seedHex: string;
  depth: number;
  noteCount: number;
  emptySubtrees: Uint32Array[]; // E_0 .. E_20
  notes: M2Note[];
  root: Uint32Array;
  rootHex: string;
  rootLanes: [string, string, string, string];
  /** Complete top-10 Merkle layers: topLevels[0] has 1024 depth-10 subtree roots, topLevels[10] = [root]. */
  topLevels: Uint32Array[][];
}

const treeCache = new Map<number, M2Tree>();

/**
 * Deterministically build benchmark BLAKE3 depth-20 Merkle tree T_t (1,024 notes).
 * Cached per treeId since each tree is deterministic and immutable.
 */
export function buildM2Tree(treeId: number): M2Tree {
  const cached = treeCache.get(treeId);
  if (cached) return cached;

  const seed = sha256(M2_TREE_SEED_DOMAIN, u32le(treeId));
  const emptySubtrees: Uint32Array[] = [new Uint32Array(8)]; // E_0 = 0x00^32
  for (let d = 0; d < M2_TREE_DEPTH; d++) {
    const prev = emptySubtrees[d]!;
    emptySubtrees.push(blake3Pair(prev, prev, M2_FLAGS_NODE));
  }

  const notes: M2Note[] = [];
  const subRoots: Uint32Array[] = [];
  for (let i = 0; i < M2_NOTE_COUNT; i++) {
    const sk = bytes32ToWords(sha256(seed, 'sk', u32le(i)));
    const noteRand = bytes32ToWords(sha256(seed, 'rand', u32le(i)));
    const low = sha256(seed, 'pos', u32le(i)).readUInt32LE(0) & ((1 << M2_SUBTREE_DEPTH) - 1);
    const leafIndex = (i << M2_SUBTREE_DEPTH) | low;
    const cm = blake3Pair(sk, noteRand, M2_FLAGS_COMMIT);
    const nf = blake3Pair(sk, cm, M2_FLAGS_NULLIFIER);
    const nfBytes = wordsToBytes32(nf);
    notes.push({
      note: i,
      leafIndex,
      sk,
      noteRand,
      cm,
      nf,
      nfHex: Buffer.from(nfBytes).toString('hex'),
      nfLanes: bytes32ToU64Lanes(nfBytes),
    });

    // Hash note commitment up 10 empty-sibling levels to get its depth-10 subtree root
    let cur = cm;
    for (let d = 0; d < M2_SUBTREE_DEPTH; d++) {
      const bit = (low >>> d) & 1;
      cur = bit === 0
        ? blake3Pair(cur, emptySubtrees[d]!, M2_FLAGS_NODE)
        : blake3Pair(emptySubtrees[d]!, cur, M2_FLAGS_NODE);
    }
    subRoots.push(cur);
  }

  const topLevels: Uint32Array[][] = [subRoots];
  let curLevel = subRoots;
  for (let d = 0; d < M2_TREE_DEPTH - M2_SUBTREE_DEPTH; d++) {
    const next: Uint32Array[] = [];
    for (let j = 0; j < curLevel.length; j += 2) {
      next.push(blake3Pair(curLevel[j]!, curLevel[j + 1]!, M2_FLAGS_NODE));
    }
    topLevels.push(next);
    curLevel = next;
  }

  const root = curLevel[0]!;
  const rootBytes = wordsToBytes32(root);
  const tree: M2Tree = {
    tree: treeId,
    seedHex: seed.toString('hex'),
    depth: M2_TREE_DEPTH,
    noteCount: M2_NOTE_COUNT,
    emptySubtrees,
    notes,
    root,
    rootHex: Buffer.from(rootBytes).toString('hex'),
    rootLanes: bytes32ToU64Lanes(rootBytes),
    topLevels,
  };
  treeCache.set(treeId, tree);
  return tree;
}

/** Verify a note's Merkle path inside tree T_t and return its 20 siblings and direction bits. */
export function m2MerklePath(tree: M2Tree, noteIndex: number): { sibs: Uint32Array[]; dirs: number[]; root: Uint32Array } {
  const n = tree.notes[noteIndex];
  if (!n) throw new RangeError(`noteIndex ${noteIndex} out of range 0..${M2_NOTE_COUNT - 1}`);
  const sibs: Uint32Array[] = [];
  const dirs: number[] = [];
  let cur = n.cm;
  for (let d = 0; d < M2_SUBTREE_DEPTH; d++) {
    const bit = (n.leafIndex >>> d) & 1;
    const sib = tree.emptySubtrees[d]!;
    dirs.push(bit);
    sibs.push(sib);
    cur = bit === 0 ? blake3Pair(cur, sib, M2_FLAGS_NODE) : blake3Pair(sib, cur, M2_FLAGS_NODE);
  }
  let topIdx = noteIndex;
  for (let d = 0; d < M2_TREE_DEPTH - M2_SUBTREE_DEPTH; d++) {
    const bit = topIdx & 1;
    const sib = tree.topLevels[d]![topIdx ^ 1]!;
    dirs.push(bit);
    sibs.push(sib);
    cur = bit === 0 ? blake3Pair(cur, sib, M2_FLAGS_NODE) : blake3Pair(sib, cur, M2_FLAGS_NODE);
    topIdx >>>= 1;
  }
  return { sibs, dirs, root: cur };
}

/** The seed of the M2 public set. */
export const m2PublicSeed = (): Buffer => sha256(M2_PUBLIC_SEED_DOMAIN);

/** Derive M2 statement k from a 32-byte seed (identical 4 verdict-output profiles as M1 & G1). */
export const deriveM2Statement = (seed: Uint8Array, k: number, tree = 0): StatementSpec => deriveStatement(seed, k, tree);

/** Statements 0 .. count - 1 of a seed for M2. */
export const deriveM2Statements = (seed: Uint8Array, count: number, tree = 0): StatementSpec[] =>
  Array.from({ length: count }, (_, k) => deriveM2Statement(seed, k, tree));

/** The "proof for another tree" rejection case: public statement 0 proved for tree T1. */
export const m2OtherTreeStatement = (): StatementSpec => deriveM2Statement(m2PublicSeed(), 0, 1);

/** Exact 12 M2 public values: ROOT[4 x u64le] || NF[4 x u64le] || CTX[4 x u56le]. */
export function m2PublicValues(spec: Pick<StatementSpec, 'tree' | 'note' | 'outputs'>): string[] {
  const tree = buildM2Tree(spec.tree);
  const note = tree.notes[spec.note];
  if (!note) throw new RangeError(`M2 note ${spec.note} out of range`);
  const ctx = ctxLanes(ctxHash(spec.outputs)).map((v) => v.toString());
  return [...tree.rootLanes, ...note.nfLanes, ...ctx];
}

/** JSON content of stark/statements/private-spend-blake3/tree.json (t=0) or other-tree.json (t=1). */
export function m2TreeJson(treeId: number): string {
  const t = buildM2Tree(treeId);
  const leafSet = new Set<number>();
  const nfSet = new Set<string>();
  let everyNoteGivesRoot = true;
  for (let i = 0; i < M2_NOTE_COUNT; i++) {
    const n = t.notes[i]!;
    leafSet.add(n.leafIndex);
    nfSet.add(n.nfHex);
    const { root } = m2MerklePath(t, i);
    if (Buffer.from(wordsToBytes32(root)).toString('hex') !== t.rootHex) everyNoteGivesRoot = false;
  }
  return JSON.stringify({
    schema: 'stark-tree-v1',
    statement: PRIVATE_SPEND_BLAKE3,
    tree: t.tree,
    domain: M2_TREE_SEED_DOMAIN,
    seedHex: t.seedHex,
    depth: t.depth,
    noteCount: t.noteCount,
    emptyLeaf: ['0', '0', '0', '0'],
    root: t.rootLanes,
    rootHex: t.rootHex,
    rootWords: Array.from(t.root),
    selfCheck: {
      everyNoteGivesRoot,
      leafIndicesDistinct: leafSet.size === M2_NOTE_COUNT,
      notes: M2_NOTE_COUNT,
      nullifiersDistinct: nfSet.size === M2_NOTE_COUNT,
    },
  }, null, 1) + '\n';
}

/** JSON content of stark/statements/private-spend-blake3/statements.json. */
export function m2StatementsJson(publicCount: number): string {
  const seed = m2PublicSeed();
  const t0 = buildM2Tree(0);
  return JSON.stringify({
    schema: 'stark-m2-statements-v1',
    statement: PRIVATE_SPEND_BLAKE3,
    seedDomain: M2_PUBLIC_SEED_DOMAIN,
    seedHex: seed.toString('hex'),
    tree: {
      tree: 0,
      domain: M2_TREE_SEED_DOMAIN,
      seedHex: t0.seedHex,
      depth: M2_TREE_DEPTH,
      noteCount: M2_NOTE_COUNT,
      rootHex: t0.rootHex,
      root: t0.rootLanes,
    },
    profiles: PROFILE_NAMES.map((name, i) => ({ profile: i, name, outputBytes: PROFILE_OUTPUT_BYTES[i] })),
    statements: deriveM2Statements(seed, publicCount).map((s) => {
      const note = t0.notes[s.note]!;
      return {
        index: s.index,
        tree: s.tree,
        note: s.note,
        leafIndex: note.leafIndex,
        nfHex: note.nfHex,
        zkSeed: s.zkSeed,
        profile: s.profile,
        ctx: ctxHash(s.outputs),
        publicValues: m2PublicValues(s),
        outputs: s.outputs,
      };
    }),
  }, null, 1) + '\n';
}
