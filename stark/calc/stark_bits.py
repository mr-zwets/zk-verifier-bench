#!/usr/bin/env python3
"""stark_bits.py: the security calculator of the STARK leaderboard (stark/RULES.md section 7).

EVERY FIGURE IS CALCULATED, NOT PROVED. The script evaluates published round-by-round bounds for one
protocol family: DEEP-ALI with batched FRI as Plonky3's batch-stark runs it (N tables, mixed heights,
preprocessed columns, LogUp, the hiding two-adic FRI PCS), over Goldilocks with an extension field.
It reads its inputs from verifying-key data (`--vk`, fixed-proof entries) or from a declaration
(`--system`, open-system entries). It never looks at a proof or at a Script.

Usage:
  python3 stark_bits.py --vk <vk.json>      [--floor 128] [--pow-cap 28] [--zk yes|no|not-at-this-pin] [--text]
  python3 stark_bits.py --system <in.json>  [--floor 128] [--pow-cap 28] [--text]
  python3 stark_bits.py --version

Output: one JSON object (`stark-calc-v1`) on standard output; `--text` prints a short summary instead.
Exit codes: 0 computed, floor met, zero-knowledge checks consistent with the declaration
            1 computed, but below the floor or a zero-knowledge check failed (`failures` says which)
            2 bad arguments or an unreadable input
            3 refused: the input is outside what this calculator covers (`refused` says why)

Provenance. This file is a packaged copy of the research calculator of zk-verifier-bench, restricted to
what `params8.py --asbuilt` uses. The functions between the BEGIN/END markers are copied without change
of arithmetic from:
  research/pq-stark/soundness/params5.py   list_size_adk, A0, B1, ladd, deep_numerator, dkt_line_log2, digest_bits
  research/pq-stark/design-t8/bytes8.py    Table, FriSet, num_chunks, lde_log_height, commitment_rounds,
                                           fold_schedule, fri_geometry, checks, t_by_height
  research/pq-stark/design-t8/params8.py   term_*, rounds, soundness, dag_degree, tables_from_vector,
                                           set_from_vector, shape_agrees
`src/stark/calc.test.ts` runs both and requires equal round figures for every registered set.
New here: the vk and declaration readers, the digest floor, the PoW cap, the zero-knowledge checks and the
three shown columns (strict digest, preprint sensitivity, quantum).

Theorems used (RULES section 7 "accepted theorems"):
  [BCIKS20] Ben-Sasson, Carmon, Ishai, Kopparty, Saraf, "Proximity Gaps for Reed-Solomon Codes",
            ePrint 2020/654: Thm 7.2, 7.4, Lemma 8.2.
  [ADK]     Atapoor, Delpech de Saint Guilhem, Kindi, ePrint 2024/1553: Thm 2 (DEEP-ALI + batched FRI,
            round-by-round knowledge soundness, list decoding), Thm 1 (round-by-round => state restoration).
  [BGKTTZ]  Block, Garreta, Katz, Thaler, Tiwari, Zajac, ePrint 2023/1071: Cor. 5 (digest term).
In-repo lemma: powers batching (one challenge and its powers; per-height ladders; roll-ins) is charged by
[BCIKS20] Thm 7.2 with the FRI step of research/pq-stark/BATCHING-PROOF.md. That proof is reviewed
internally only. Every row therefore carries `restsOn`.
Preprint column: the line count of ePrint 2026/2056 ("DKT26", Thm 5.12). Sensitivity only, never ranked.
BCHKS25 (ePrint 2025/2055) is not implemented.

Standard library only. Python 3.9 or later.
"""
import json
import math
import sys
from dataclasses import dataclass

VERSION = '1.0.0'
NAME = 'stark_bits'
STATUS = 'calculated, not proved'
RESTS_ON = 'powers batching, internally reviewed only'
ZK_LABEL = 'by construction; FRI-layer hiding open'
POW_CAP_DEFAULT = 28
# RULES section 7: the 128 board needs h >= 32 and the 100 board h >= 25. Shorter digests are refused.
DIGEST_FLOOR_BYTES = {128: 32, 100: 25}

P_GL = 2 ** 64 - 2 ** 32 + 1
lg = math.log2
M_RANGE = tuple(range(3, 25))


class Refused(Exception):
    """The input is outside what the calculator covers. Not an error of the calculator."""


class BadInput(Exception):
    """The input cannot be read."""


# ===================================================================== BEGIN copied: params5.py
def list_size_adk(m, rho, N):
    """[ADK] Thm 2 item 1: L = m / (rho - 2m/|D|)."""
    return m / (rho - 2.0 * m / N)


def A0(m, rho, N, lq):
    """[BCIKS] Thm 7.4 / [ADK] Thm 2 eps_3: (m+1/2)^7 |D|^2 / (3 rho^{3/2} q), as log2."""
    return 7 * lg(m + 0.5) + 2 * lg(N) - lg(3) - 1.5 * lg(rho) - lq


def B1(m, rho, N, lq):
    """[BCIKS] Thm 7.2/7.4 second term (weighted agreement): (2m+1)(M n + 1) / (sqrt(rho) q) with M n = |D0|, as log2."""
    return lg(2 * m + 1) + lg(N + 1) - 0.5 * lg(rho) - lq


def ladd(*xs):
    """log2(sum 2^x)."""
    mx = max(xs)
    return mx + lg(sum(2 ** (x - mx) for x in xs))


def deep_numerator(d, k, f, ell, combo=2, chunks=None):
    """[ADK] Thm 2 item 2 numerator max{d(k+ - 1) + (k-1), k + (f-1) ell + (k+ - 1)}, k+ = k + 2; with Plonky3's chunked
    form (c+1) k + combo - 1 (p3-security deep.rs) when `chunks` is given. Conservative max of all forms."""
    kp = k + 2
    v = max(d * (kp - 1) + (k - 1), k + (f - 1) * ell + (kp - 1))
    if chunks is not None:
        v = max(v, d * (k + combo - 1) + (k - 1), (chunks + 1) * k + combo - 1)
    return v


def dkt_line_log2(m, rho, N):
    """SENSITIVITY: ePrint 2026/2056 Thm 5.12 line count C = 8 n (m+1/2)^3 / (3 rho), as log2 (p3-security proximity.rs)."""
    return 3 + lg(N) + 3 * lg(m + 0.5) - lg(3) - lg(rho)


def digest_bits(h, strict=False):
    """Merkle/RO collision term. Convention (Track 4, ethSTARK, Plonky3): 4h. strict: BGKTTZ Cor. 5's 3(Q^2+1)/2^(8h)
    must stay <= Q 2^-lambda for all Q <= 2^lambda  =>  lambda <= 4h - log2(3)/2."""
    return 4 * h - (0.5 * lg(3) if strict else 0)
# ===================================================================== END copied: params5.py


# ===================================================================== BEGIN copied: bytes8.py
@dataclass
class Table:
    """One batch-stark instance (AIR). Widths in base columns, before ZK random columns."""
    name: str
    log_n: int                       # trace rows 2^log_n (before ZK doubling)
    width: int                       # main trace columns
    main_next: bool = True           # AIR reads the next row of the main trace
    pre_width: int = 0               # preprocessed columns (committed in the vk)
    pre_next: bool = False           # AIR reads the next preprocessed row
    num_constraints: int = 1         # all constraints folded by alpha, AIR + LogUp
    max_deg: int = 2                 # Plonky3 constraint degree (periodic-aware sizing, AIR-SPEC.md)
    num_lookups: int = 0             # LogUp fraction columns (permutation trace = num_lookups + 1 EF columns)
    interactions_per_row: int = 0    # LogUp denominator factors per row (sends + receives)
    bus_width: int = 0               # widest payload W
    public_values: int = 0
    periodic: int = 0                # periodic columns (no proof bytes, verifier evaluates them)


@dataclass
class FriSet:
    name: str
    D: int = 3                       # extension degree (CubicTrinomialExtensionField)
    log_blowup: int = 9
    max_log_arity: int = 3
    log_final_poly_len: int = 8
    Q: int = 24
    query_pow: int = 24
    commit_pow: int = 2
    batch_pow: int = 20
    ood_pow: int = 0
    lookup_pow: int = 0
    zk: bool = True
    rc: int = 3                      # random codewords (HidingFriPcs num_random_codewords, >= D)
    salt: int = 2                    # salt elements per matrix per row (MerkleTreeHidingMmcs SALT_ELEMS)
    cap: int = 0                     # Merkle cap height
    digest: int = 32


def num_chunks(t: Table, zk: bool) -> int:
    z = 1 if zk else 0
    return (2 ** z) * (1 << (max(t.max_deg + z, 2) - 1 - 1).bit_length())


def lde_log_height(t: Table, s: FriSet) -> int:
    return t.log_n + (1 if s.zk else 0) + s.log_blowup


@dataclass
class Matrix:
    table: str
    kind: str          # random | main | quotient | pre | perm
    log_h: int         # log2 LDE height
    width: int         # committed base columns (incl. random columns)
    salted: bool
    points: int        # opening points
    opened_per_point: int   # extension values per point (incl. random-codeword values)
    mask_log: int      # log2(domain.size()/2) for the hiding budget


def commitment_rounds(tables, s: FriSet):
    """Commitment rounds in batch-stark order. Returns [(round_name, in_proof, [Matrix])]."""
    rc = s.rc if s.zk else 0
    out = []
    if s.zk:
        out.append(('random', True, [Matrix(t.name, 'random', lde_log_height(t, s), s.D + rc, True, 1, s.D + rc,
                                            t.log_n) for t in tables]))
    out.append(('main', True, [Matrix(t.name, 'main', lde_log_height(t, s), t.width + rc, s.zk,
                                      2 if t.main_next else 1, t.width + rc, t.log_n) for t in tables]))
    q = []
    for t in tables:
        for _ in range(num_chunks(t, s.zk)):
            q.append(Matrix(t.name, 'quotient', lde_log_height(t, s), s.D + rc, s.zk, 1, s.D + rc, t.log_n))
    out.append(('quotient', True, q))
    pre = [Matrix(t.name, 'pre', lde_log_height(t, s), t.pre_width, s.zk, 2 if t.pre_next else 1, t.pre_width,
                  t.log_n) for t in tables if t.pre_width]
    if pre:
        out.append(('pre', False, pre))       # root lives in the verifying key
    perm = [Matrix(t.name, 'perm', lde_log_height(t, s), (t.num_lookups + 1) * s.D + rc, s.zk, 2,
                   (t.num_lookups + 1) * s.D + rc, t.log_n) for t in tables if t.num_lookups]
    if perm:
        out.append(('perm', True, perm))
    return out


def fold_schedule(input_log_heights, log_final_height, max_log_arity):
    hs = sorted(set(input_log_heights), reverse=True)
    if not hs or hs[0] <= log_final_height:
        return []
    h, nxt, sched = hs[0], 1, []
    while h > log_final_height:
        a = min(h - log_final_height, max_log_arity)
        if nxt < len(hs):
            a = min(a, h - hs[nxt])
        sched.append(a)
        h -= a
        if nxt < len(hs) and hs[nxt] == h:
            nxt += 1
    return sched


def fri_geometry(tables, s: FriSet):
    heights = sorted({lde_log_height(t, s) for t in tables}, reverse=True)
    lfh = s.log_blowup + s.log_final_poly_len
    sched = fold_schedule(heights, lfh, s.max_log_arity)
    rounds, h = [], heights[0]
    for a in sched:
        hn = h - a
        rounds.append(dict(h_in=h, log_arity=a, h_out=hn, tree_h=hn, rollin=(hn in heights[1:])))
        h = hn
    return dict(heights=heights, log_final_height=lfh, schedule=sched, rounds=rounds)


def checks(tables, s: FriSet):
    """Shape checks the verifying key must enforce (DESIGN-T8 sec. 2.3, 2.4, 6.4)."""
    g = fri_geometry(tables, s)
    lfh = g['log_final_height']
    out = {}
    strict = [(t.name, lde_log_height(t, s)) for t in tables]
    out['strict_height'] = dict(ok=all(h > lfh for _, h in strict) if s.log_final_poly_len > 0 else True,
                                rule=f'log_lde_height > log_final_poly_len + log_blowup = {lfh}',
                                heights={n: h for n, h in strict})
    out['arity_grid'] = dict(ok=all(a == s.max_log_arity for a in g['schedule']), schedule=g['schedule'],
                             note='every round folds by the full arity, every input height is reached exactly')
    hid = []
    if s.zk:
        for rname, _, mats in commitment_rounds(tables, s):
            for m in mats:
                need = 2 * (s.D * max(m.points, 1) + s.Q)
                hid.append(dict(round=rname, table=m.table, mask=2 ** m.mask_log, need=need, ok=2 ** m.mask_log >= need))
    out['hiding_budget'] = dict(ok=all(x['ok'] for x in hid), rows=hid,
                                rule='mask_height = domain.size()/2 >= 2*(D*points + Q)')
    out['rc_ge_D'] = dict(ok=(not s.zk) or s.rc >= s.D)
    out['ok'] = all(v['ok'] for v in out.values())
    return out


def t_by_height(tables, s: FriSet):
    """Batching ladder length per LDE height (Plonky3 open_inputs: one alpha' ladder per height)."""
    out = {}
    for _, _, mats in commitment_rounds(tables, s):
        for m in mats:
            out[m.log_h] = out.get(m.log_h, 0) + m.points * m.opened_per_point
    return dict(sorted(out.items(), reverse=True))
# ===================================================================== END copied: bytes8.py


# ===================================================================== BEGIN copied: params8.py
def log_q(D):
    return D * lg(P_GL)


def term_logup(tables, s, m):
    lt = [t for t in tables if t.num_lookups]
    if not lt:
        return None
    rho = 2.0 ** -s.log_blowup
    Lmax = max(list_size_adk(m, rho, 2 ** lde_log_height(t, s)) for t in tables)
    N = sum(t.interactions_per_row * 2 ** t.log_n for t in lt)
    W = max(t.bus_width for t in lt)
    return log_q(s.D) - lg(Lmax * N * (W + 2))


def term_ali(tables, s, m):
    rho = 2.0 ** -s.log_blowup
    tot = sum(list_size_adk(m, rho, 2 ** lde_log_height(t, s)) * t.num_constraints for t in tables)
    return log_q(s.D) - lg(tot)


def term_deep(tables, s, m):
    rho = 2.0 ** -s.log_blowup
    tot = 0.0
    for t in tables:
        k = 2 ** (t.log_n + (1 if s.zk else 0))
        c = num_chunks(t, s.zk)
        num = deep_numerator(t.max_deg, k, c, k, 2, c)
        L = list_size_adk(m, rho, 2 ** lde_log_height(t, s))
        tot += L * L * num
    return log_q(s.D) - lg(tot)


def term_batch(tables, s, m, per_height=True, sharp=False):
    """Batching round. per_height: sum over LDE heights of (t_h - 1)(A0 + B1) (DESIGN-T8 6.3, one alpha' ladder
    per height). Conservative default: every height is charged at the TOP domain size N_max."""
    rho = 2.0 ** -s.log_blowup
    lq = log_q(s.D)
    th = t_by_height(tables, s)
    top = max(th)
    if not per_height:
        th = {top: sum(th.values())}
    tot = 0.0
    for h, t in th.items():
        N = 2 ** (h if sharp else top)
        a0, b1 = A0(m, rho, N, lq), B1(m, rho, N, lq)
        tot += (t - 1) * (2 ** a0 + 2 ** b1)
    return -lg(tot)


def term_folds(tables, s, m, rollin_charge=True):
    rho = 2.0 ** -s.log_blowup
    lq = log_q(s.D)
    g = fri_geometry(tables, s)
    N = 2 ** g['heights'][0]
    a0, b1 = A0(m, rho, N, lq), B1(m, rho, N, lq)
    out = []
    for r in g['rounds']:
        a = 2 ** r['log_arity']
        coef = a if (r['rollin'] and rollin_charge) else a - 1
        out.append(-ladd(lg(coef) + a0 + 2 * (r['h_out'] - g['heights'][0]), lg(a) + b1))
    return out


def term_query(s, m):
    rho = 2.0 ** -s.log_blowup
    return -s.Q * lg(math.sqrt(rho) * (1 + 1 / (2 * m)))


def rounds(tables, s, m, per_height=True, rollin_charge=True, sharp=False):
    r = {}
    lu = term_logup(tables, s, m)
    if lu is not None:
        r['logup'] = lu + s.lookup_pow
    r['ali'] = term_ali(tables, s, m)                       # no PoW site before alpha in batch-stark
    r['deep'] = term_deep(tables, s, m) + s.ood_pow
    r['batch'] = term_batch(tables, s, m, per_height, sharp) + s.batch_pow
    for i, f in enumerate(term_folds(tables, s, m, rollin_charge)):
        r[f'fold{i + 1}'] = f + s.commit_pow
    r['query'] = term_query(s, m) + s.query_pow
    return r


def soundness(tables, s, per_height=True, rollin_charge=True, m=None, sharp=False):
    best = None
    for mm in ([m] if m else M_RANGE):
        r = rounds(tables, s, mm, per_height, rollin_charge, sharp)
        lam_iop = min(r.values())
        if best is None or lam_iop > best['lam_iop']:
            best = dict(m=mm, rounds={k: round(v, 2) for k, v in r.items()}, lam_iop=round(lam_iop, 2),
                        binding=min(r, key=r.get))
    h = s.digest
    best['lam'] = round(min(best['lam_iop'], digest_bits(h)), 2)
    best['lam_strict'] = round(min(best['lam_iop'], digest_bits(h, True)), 2)
    best['label'] = 'JB, powers batching by BCIKS20 Thm 7.2 (FRI step proved in BATCHING-PROOF.md; internally reviewed, not externally)'
    return best


DEG0 = {'public', 'const', 'ext_const', 'challenge', 'perm_value', 'is_transition'}
DEG1 = {'main', 'pre', 'perm', 'periodic', 'is_first_row', 'is_last_row'}


def dag_degree(dag):
    """Constraint degree from the exported DAG, in units of n - 1: columns, periodic columns and the first/last-row
    selectors count 1, is_transition 0 (polynomial degree 1). Periodic columns are charged 1 although Plonky3 charges
    (n - n/P)/(n - 1) < 1, so this is >= Plonky3's degree (conservative for the DEEP numerator)."""
    d = []
    for nd in dag['nodes']:
        op = nd['op']
        if op in DEG0:
            d.append(0)
        elif op in DEG1:
            d.append(1)
        elif op in ('add', 'sub'):
            d.append(max(d[nd['a']], d[nd['b']]))
        elif op == 'mul':
            d.append(d[nd['a']] + d[nd['b']])
        elif op == 'neg':
            d.append(d[nd['a']])
        else:
            raise ValueError('DAG op ' + op)
    return max(d[c['node']] for c in dag['constraints'])


def tables_from_vector(v):
    sh = v['shape']
    out = []
    for I, dag in zip(sh['instances'], v['dag']):
        lk = dag.get('lookups') or []
        out.append(Table(I['label'], I['log_n'], I['width'], main_next=I['opens_next'],
                         pre_width=I['preprocessed_width'], pre_next=I['preprocessed_next'],
                         num_constraints=len(dag['constraints']), max_deg=dag_degree(dag),
                         num_lookups=I['num_lookups'],
                         interactions_per_row=sum(len(l['elements']) for l in lk),
                         bus_width=max([len(e) for l in lk for e in l['elements']] or [0]),
                         public_values=I['num_public_values'], periodic=I['num_periodic']))
    return out


def set_from_vector(v):
    s = v['set']
    return FriSet(s['name'], D=s['ext'], log_blowup=s['log_blowup'], max_log_arity=s['max_log_arity'],
                  log_final_poly_len=s['log_final_poly_len'], Q=s['num_queries'], query_pow=s['query_pow_bits'],
                  commit_pow=s['commit_pow_bits'], batch_pow=s['batch_pow_bits'], ood_pow=s['ood_pow_bits'],
                  lookup_pow=s['lookup_pow_bits'], zk=bool(s['zk']), rc=s['num_random_codewords'] if s['zk'] else 0,
                  salt=s['salt'] if s['zk'] else 0, cap=s['cap_height'], digest=s['digest'])


def shape_agrees(v, tables, s):
    """The byte model's view of the VK equals the exported shape (rounds, widths, heights, points, chunks, schedule)."""
    sh = v['shape']
    errs = []
    for t, I in zip(tables, sh['instances']):
        if num_chunks(t, s.zk) != I['num_chunks']:
            errs.append(f"{t.name}: chunks model {num_chunks(t, s.zk)} != shape {I['num_chunks']} (DAG degree {t.max_deg})")
        if lde_log_height(t, s) != I['log_lde']:
            errs.append(f'{t.name}: log_lde')
    g = fri_geometry(tables, s)
    if g['schedule'] != sh['log_arities']:
        errs.append(f"schedule {g['schedule']} != {sh['log_arities']}")
    names = {'random': 'random', 'main': 'trace', 'quotient': 'quotient', 'pre': 'preprocessed', 'perm': 'permutation'}
    model = [(names[r], sorted((m.log_h, m.width, m.points) for m in mats)) for r, _, mats in commitment_rounds(tables, s)]
    real = [(r['name'], sorted((m['log_height'], m['width'], m['points']) for m in r['matrices'])) for r in sh['rounds']]
    if sorted(model) != sorted(real):
        errs.append(f'commitment rounds differ: model {model} shape {real}')
    th = {}
    for r in sh['rounds']:
        for m in r['matrices']:
            th[m['log_height']] = th.get(m['log_height'], 0) + m['points'] * m['width']
    if th != t_by_height(tables, s):
        errs.append(f't_by_height model {t_by_height(tables, s)} shape {th}')
    return errs
# ===================================================================== END copied: params8.py


# ===================================================================== new: preprint sensitivity column
def rounds_preprint(tables, s, m):
    """SENSITIVITY ONLY, NEVER RANKED. The rounds above with the Johnson-regime line count of ePrint 2026/2056
    (DKT26, Thm 5.12) in place of [BCIKS20] Thm 7.2/7.4: C = 8 n (m+1/2)^3 / (3 rho), list size (m+1/2)/sqrt(rho).
    For one table it is params5.rounds_p3 with regime 'DKT'. For several tables the sums over tables, heights and
    roll-ins are formed as in `rounds`. A 2026 preprint, not peer reviewed."""
    rho = 2.0 ** -s.log_blowup
    lq = log_q(s.D)
    g = fri_geometry(tables, s)
    N = 2 ** g['heights'][0]
    L = (m + 0.5) / math.sqrt(rho)
    C = dkt_line_log2(m, rho, N)
    r = {}
    lt = [t for t in tables if t.num_lookups]
    if lt:
        n_int = sum(t.interactions_per_row * 2 ** t.log_n for t in lt)
        r['logup'] = lq - lg(L * n_int * (max(t.bus_width for t in lt) + 2)) + s.lookup_pow
    r['ali'] = lq - lg(L) - lg(sum(t.num_constraints for t in tables))
    num = 0
    for t in tables:
        k = 2 ** (t.log_n + (1 if s.zk else 0))
        c = num_chunks(t, s.zk)
        num += deep_numerator(t.max_deg, k, c, k, 2, c)
    r['deep'] = lq - lg(L) - lg(num) + s.ood_pow
    r['batch'] = lq - lg(sum(t - 1 for t in t_by_height(tables, s).values())) - C + s.batch_pow
    for i, f in enumerate(g['rounds']):
        a = 2 ** f['log_arity']
        r[f'fold{i + 1}'] = lq - lg(a if f['rollin'] else a - 1) - C + s.commit_pow
    r['query'] = -s.Q * lg(math.sqrt(rho) * (1 + 1 / (2 * m))) + s.query_pow
    return r


def preprint(tables, s):
    best = None
    for m in M_RANGE:
        r = rounds_preprint(tables, s, m)
        lam = min(r.values())
        if best is None or lam > best[0]:
            best = (lam, m, r)
    lam, m, r = best
    return dict(label='sensitivity only, never ranked: line count of ePrint 2026/2056 (DKT26, Thm 5.12), a preprint; '
                      'BCHKS25 (ePrint 2025/2055) is not implemented',
                lambdaIop=round(lam, 2), bindingRound=min(r, key=r.get), m=m, rounds={k: round(v, 2) for k, v in r.items()})


# ===================================================================== new: inputs
def _need(d, key, kind, where):
    if not isinstance(d, dict) or key not in d:
        raise BadInput(f'{where}: missing "{key}"')
    v = d[key]
    if kind is int and (isinstance(v, bool) or not isinstance(v, int) or v < 0):
        raise BadInput(f'{where}.{key}: expected a non-negative integer')
    if kind is bool and not isinstance(v, bool):
        raise BadInput(f'{where}.{key}: expected true or false')
    if kind is str and not isinstance(v, str):
        raise BadInput(f'{where}.{key}: expected a string')
    if kind is dict and not isinstance(v, dict):
        raise BadInput(f'{where}.{key}: expected an object')
    return v


def load_vk(path):
    """`stark-vk-v1` (prover `vk` output plus the harness's `calc`): params, shape, dag. Returns tables, set and
    the list of inputs as read."""
    try:
        with open(path) as fh:
            vk = json.load(fh)
    except (OSError, ValueError) as e:
        raise BadInput(f'{path}: {e}')
    if not isinstance(vk, dict) or vk.get('schema') != 'stark-vk-v1':
        raise BadInput(f'{path}: expected schema "stark-vk-v1"')
    for k in ('params', 'shape', 'dag'):
        if k not in vk:
            raise BadInput(f'{path}: missing "{k}"')
    fmt = vk.get('format')
    if fmt != 'p3b-v1':
        raise Refused(f'no calculator for proof format "{fmt}": only p3b-v1 (Plonky3 batch-stark, Goldilocks, SHA-256)')
    v = dict(set=vk['params'], shape=vk['shape'], dag=vk['dag'])
    try:
        tables, s = tables_from_vector(v), set_from_vector(v)
        errs = shape_agrees(v, tables, s)
        sh, pr = vk['shape'], vk['params']
        # the set parameters and the shape are two views of one verifying key: they must not disagree
        for a, b, what in ((sh['num_queries'], pr['num_queries'], 'num_queries'), (sh['log_blowup'], pr['log_blowup'], 'log_blowup'),
                           (sh['cap_height'], pr['cap_height'], 'cap_height'), (sh['digest'], pr['digest'], 'digest'),
                           (sh['ext'], pr['ext'], 'ext'), (sh['final_poly_len'], 2 ** pr['log_final_poly_len'], 'final_poly_len'),
                           (sh['batch_pow'], pr['batch_pow_bits'] > 0, 'batch_pow'), (sh['commit_pow'], pr['commit_pow_bits'] > 0, 'commit_pow'),
                           (sh['query_pow'], pr['query_pow_bits'] > 0, 'query_pow'), (sh['ood_pow'], pr['ood_pow_bits'] > 0, 'ood_pow'),
                           (sh['lookup_pow'], pr['lookup_pow_bits'] > 0, 'lookup_pow')):
            if a != b:
                errs.append(f'params and shape disagree on {what}: {b} != {a}')
    except (KeyError, TypeError, ValueError, IndexError) as e:
        raise BadInput(f'{path}: verifying-key data is malformed: {e!r}')
    if errs:
        raise Refused('the verifying-key shape is not the one this calculator models: ' + '; '.join(errs))
    if vk.get('set') not in (None, s.name):
        raise BadInput(f'{path}: "set" is {vk.get("set")!r} but params.name is {s.name!r}')
    return tables, s, dict(source='vk', field='goldilocks', hash='sha256', zk_declared='yes' if s.zk else 'no')


ACCEPTED_THEOREMS = {
    'logup': ['Haboeck 2022/1530 with the [ADK] Thm 2 list size'],
    'ali': ['[ADK] Thm 2 item 1'],
    'deep': ['[ADK] Thm 2 item 2'],
    'batch': ['[BCIKS20] Thm 7.2 (powers batching, BATCHING-PROOF.md)'],
    'fold': ['[BCIKS20] Lemma 8.2 with Thm 7.2/7.4 ([ADK] Thm 2 item 4)'],
    'query': ['[ADK] Thm 2 item 5'],
    'digest': ['[BGKTTZ] Cor. 5'],
}


def load_system(path):
    """Open-system input (`stark-calc-input-v1`): the entrant declares every input. Only the module `fri-deep`
    exists: DEEP-ALI with batched FRI in the Plonky3 batch-stark arrangement, Goldilocks, SHA-256. Anything else
    is refused ("no calculator"). The declaration must name the theorem of every round and the transcript order;
    both must be the ones this module computes."""
    try:
        with open(path) as fh:
            x = json.load(fh)
    except (OSError, ValueError) as e:
        raise BadInput(f'{path}: {e}')
    if not isinstance(x, dict) or x.get('schema') != 'stark-calc-input-v1':
        raise BadInput(f'{path}: expected schema "stark-calc-input-v1"')
    w = 'system'
    if _need(x, 'module', str, w) != 'fri-deep':
        raise Refused(f'no calculator module "{x["module"]}": only "fri-deep" (FRI / DEEP-FRI) exists')
    if _need(x, 'field', str, w) != 'goldilocks':
        raise Refused(f'no calculator for field "{x["field"]}": only goldilocks')
    if _need(x, 'hash', str, w) != 'sha256':
        raise Refused(f'no calculator for hash "{x["hash"]}": only sha256')
    f = _need(x, 'fri', dict, w)
    p = _need(f, 'powBits', dict, w + '.fri')
    z = _need(x, 'zk', dict, w)
    declared = _need(z, 'declared', str, w + '.zk')
    if declared not in ('yes', 'no', 'not at this pin'):
        raise BadInput(f'{w}.zk.declared: expected yes, no or "not at this pin"')
    hiding = declared == 'yes'
    s = FriSet(str(x.get('name', 'declared')), D=_need(x, 'extensionDegree', int, w),
               log_blowup=_need(f, 'logBlowup', int, w + '.fri'), max_log_arity=_need(f, 'maxLogArity', int, w + '.fri'),
               log_final_poly_len=_need(f, 'logFinalPolyLen', int, w + '.fri'), Q=_need(f, 'queries', int, w + '.fri'),
               query_pow=_need(p, 'query', int, w + '.fri.powBits'), commit_pow=_need(p, 'commit', int, w + '.fri.powBits'),
               batch_pow=_need(p, 'batch', int, w + '.fri.powBits'), ood_pow=_need(p, 'ood', int, w + '.fri.powBits'),
               lookup_pow=_need(p, 'lookup', int, w + '.fri.powBits'), zk=hiding,
               rc=_need(z, 'randomCodewords', int, w + '.zk') if hiding else 0,
               salt=_need(z, 'saltElements', int, w + '.zk') if hiding else 0,
               cap=_need(f, 'capHeight', int, w + '.fri'), digest=_need(x, 'digestBytes', int, w))
    tables = []
    tl = x.get('tables')
    if not isinstance(tl, list) or not tl:
        raise BadInput(f'{w}.tables: expected a non-empty list')
    for i, t in enumerate(tl):
        q = f'{w}.tables[{i}]'
        tables.append(Table(str(t.get('name', i)) if isinstance(t, dict) else str(i), _need(t, 'logN', int, q), _need(t, 'width', int, q),
                            main_next=_need(t, 'opensNext', bool, q), pre_width=_need(t, 'preprocessedWidth', int, q),
                            pre_next=_need(t, 'preprocessedNext', bool, q), num_constraints=_need(t, 'constraints', int, q),
                            max_deg=_need(t, 'maxDegree', int, q), num_lookups=_need(t, 'lookups', int, q),
                            interactions_per_row=_need(t, 'interactionsPerRow', int, q), bus_width=_need(t, 'busWidth', int, q),
                            public_values=_need(t, 'publicValues', int, q), periodic=_need(t, 'periodic', int, q)))
    if s.D < 1 or s.Q < 1 or s.log_blowup < 1 or s.max_log_arity < 1 or any(t.num_constraints < 1 or t.max_deg < 1 or t.width < 1 for t in tables):
        raise BadInput(f'{w}: extension degree, queries, blowup, arity, constraints, degree and width must be positive')
    # theorem per round and transcript order: must be what the module computes
    order = list(rounds(tables, s, M_RANGE[0]).keys())
    if x.get('transcriptOrder') != order:
        raise Refused(f'transcript order {x.get("transcriptOrder")!r} is not the one module fri-deep computes: {order!r}')
    th = _need(x, 'theorems', dict, w)
    for rnd in order + ['digest']:
        fam = 'fold' if rnd.startswith('fold') else rnd
        if th.get(rnd) not in ACCEPTED_THEOREMS[fam]:
            raise Refused(f'round "{rnd}": theorem {th.get(rnd)!r} is not one this module computes: {ACCEPTED_THEOREMS[fam]!r}')
    return tables, s, dict(source='declared', field='goldilocks', hash='sha256', zk_declared=declared)


# ===================================================================== new: the report
def calculate(tables, s, meta, floor=128, pow_cap=POW_CAP_DEFAULT, zk_declared=None):
    if floor not in DIGEST_FLOOR_BYTES:
        raise Refused(f'no {floor}-bit board: floors are {sorted(DIGEST_FLOOR_BYTES)}')
    min_h = DIGEST_FLOOR_BYTES[floor]
    if s.digest < min_h:
        raise Refused(f'digest of {s.digest} bytes ({8 * s.digest} bits): the {floor}-bit board needs at least {min_h} bytes')
    if s.digest > 32:
        raise Refused(f'digest of {s.digest} bytes: SHA-256 gives at most 32')
    sites = dict(lookup=s.lookup_pow, ood=s.ood_pow, batch=s.batch_pow, commit=s.commit_pow, query=s.query_pow)
    for site, bits in sites.items():
        if bits > pow_cap:
            raise Refused(f'{bits} proof-of-work bits at the {site} site: at most {pow_cap} per site')
    g = fri_geometry(tables, s)
    ck = checks(tables, s)
    if not ck['strict_height']['ok']:
        raise Refused('an input is not higher than the final FRI layer (' + ck['strict_height']['rule'] + ')')
    rho = 2.0 ** -s.log_blowup
    for t in tables:
        if rho - 2.0 * M_RANGE[-1] / 2 ** lde_log_height(t, s) <= 0:
            raise Refused(f'table {t.name}: the evaluation domain is too small for the list-size bound')

    snd = soundness(tables, s)
    zk_declared = zk_declared or meta['zk_declared']
    salt_bits = 64 * s.salt if s.zk else 0
    zk = dict(declared=zk_declared, label=ZK_LABEL, bitsCredited=0, hiding=bool(s.zk),
              hidingBudget=bool(ck['hiding_budget']['ok']) if s.zk else None,
              randomCodewords=s.rc, randomCodewordsAtLeastDegree=bool(ck['rc_ge_D']['ok']) if s.zk else None,
              saltBits=salt_bits,
              saltNote='8 bytes per salt element; two Goldilocks elements carry 2*log2(p) = 128 - 6.7e-10 bits of entropy')
    zk['ok'] = True if zk_declared != 'yes' else bool(s.zk and ck['hiding_budget']['ok'] and ck['rc_ge_D']['ok'] and salt_bits >= 128)

    lam_iop_exact = max(min(rounds(tables, s, m).values()) for m in M_RANGE)
    lam_exact = min(lam_iop_exact, digest_bits(s.digest))
    failures = []
    if lam_exact < floor:
        failures.append(f'lambda {lam_exact:.2f} is below the {floor}-bit floor')
    if not zk['ok']:
        failures.append('zero knowledge is declared but a check failed (hiding set, hiding budget, random codewords >= extension degree, salt >= 128 bits)')

    def theorem(rnd):
        return ACCEPTED_THEOREMS['fold' if rnd.startswith('fold') else rnd][0]

    rests = RESTS_ON
    if len(g['heights']) > 1:
        rests += '; per-height batching and roll-in charges (BATCHING-PROOF.md), internally reviewed only'
    if any(t.num_lookups for t in tables):
        rests += '; LogUp round (Haboeck 2022/1530) is outside the accepted list of RULES section 7'
    return dict(
        schema='stark-calc-v1', calculator=NAME, version=VERSION, status=STATUS,
        module='fri-deep', input=meta['source'], set=s.name, floor=floor,
        lambdaIop=snd['lam_iop'], bindingRound=snd['binding'], m=snd['m'], regime='Johnson (list decoding)',
        rounds=snd['rounds'], theorems={k: theorem(k) for k in snd['rounds']} | {'digest': ACCEPTED_THEOREMS['digest'][0]},
        **{'lambda': snd['lam']}, digestBits=digest_bits(s.digest),
        strictDigest=snd['lam_strict'],
        strictDigestNote='min(lambdaIop, 4h - log2(3)/2): the strict reading of [BGKTTZ] Cor. 5; shown, not ranked',
        restsOn=rests,
        preprint=preprint(tables, s),
        quantum=dict(bits=round(8 * s.digest / 3, 2),
                     label='generic quantum collision search (BHT) on the h-byte digest, 8h/3 bits; the figures above are classical'),
        zk=zk,
        pow=dict(capBitsPerSite=pow_cap, bitsPerSite=sites,
                 note='bits are counted only in the round whose challenge follows the PoW; that the nonce is hashed with the full '
                      'transcript state, checked in Script and does not amortize is a matter for the written argument'),
        digest=dict(bytes=s.digest, hash=meta['hash'], floorMinBytes=min_h),
        inputs=dict(field=meta['field'], extensionDegree=s.D, logBlowup=s.log_blowup, queries=s.Q, maxLogArity=s.max_log_arity,
                    logFinalPolyLen=s.log_final_poly_len, capHeight=s.cap, ldeLogHeights=g['heights'], foldLogArities=g['schedule'],
                    batchedOpeningsPerHeight={str(k): v for k, v in t_by_height(tables, s).items()},
                    randomCodewords=s.rc, saltElements=s.salt,
                    tables=[dict(name=t.name, logN=t.log_n, width=t.width, constraints=t.num_constraints, maxDegree=t.max_deg,
                                 quotientChunks=num_chunks(t, s.zk), openingPoints=2 if t.main_next else 1,
                                 preprocessedWidth=t.pre_width, lookups=t.num_lookups, interactionsPerRow=t.interactions_per_row,
                                 busWidth=t.bus_width, publicValues=t.public_values, periodic=t.periodic) for t in tables]),
        shapeChecks=dict(strictHeight=ck['strict_height']['ok'], fullArity=ck['arity_grid']['ok']),
        meetsFloor=lam_exact >= floor, failures=failures, refused=None)


def text(r):
    if r.get('refused'):
        return f"{NAME} {VERSION}: REFUSED: {r['refused']}"
    lines = [f"{NAME} {VERSION} ({r['status']}), set {r['set']}, input {r['input']}, floor {r['floor']}",
             f"  lambda_IOP {r['lambdaIop']} (binding {r['bindingRound']}, m={r['m']}, {r['regime']}); lambda {r['lambda']}; strict digest {r['strictDigest']}",
             '  rounds: ' + ', '.join(f'{k} {v:.2f}' for k, v in r['rounds'].items()),
             f"  rests on: {r['restsOn']}",
             f"  preprint sensitivity (never ranked): lambda_IOP {r['preprint']['lambdaIop']} (binding {r['preprint']['bindingRound']}, m={r['preprint']['m']})",
             f"  quantum: about {r['quantum']['bits']} bits ({r['quantum']['label']})",
             f"  zero knowledge: declared {r['zk']['declared']}; {r['zk']['label']}; hiding budget {r['zk']['hidingBudget']}, salt {r['zk']['saltBits']} bits; ok {r['zk']['ok']}",
             f"  meets the floor: {r['meetsFloor']}" + (''.join('\n  FAILED: ' + f for f in r['failures']))]
    return '\n'.join(lines)


def main(argv):
    args = list(argv)
    if '--version' in args:
        print(f'{NAME} {VERSION}')
        return 0

    def opt(name, default=None):
        if name in args:
            i = args.index(name)
            if i + 1 >= len(args):
                raise BadInput(f'{name} needs a value')
            v = args[i + 1]
            del args[i:i + 2]
            return v
        return default
    as_text = '--text' in args
    if as_text:
        args.remove('--text')
    out = None
    try:
        vk, system = opt('--vk'), opt('--system')
        floor, pow_cap, zk_decl = opt('--floor', '128'), opt('--pow-cap', str(POW_CAP_DEFAULT)), opt('--zk')
        if args or (vk is None) == (system is None):
            raise BadInput('usage: stark_bits.py (--vk FILE | --system FILE) [--floor 128] [--pow-cap 28] [--zk yes|no|not-at-this-pin] [--text]')
        if not floor.isdigit() or not pow_cap.isdigit():
            raise BadInput('--floor and --pow-cap take integers')
        if zk_decl not in (None, 'yes', 'no', 'not-at-this-pin'):
            raise BadInput('--zk takes yes, no or not-at-this-pin')
        if zk_decl is not None and system is not None:
            raise BadInput('--zk goes with --vk; a --system file declares it itself')
        tables, s, meta = load_vk(vk) if vk is not None else load_system(system)
        out = calculate(tables, s, meta, int(floor), int(pow_cap), None if zk_decl is None else zk_decl.replace('-', ' '))
        code = 0 if not out['failures'] else 1
    except Refused as e:
        out = dict(schema='stark-calc-v1', calculator=NAME, version=VERSION, status=STATUS, refused=str(e))
        code = 3
    except BadInput as e:
        print(f'{NAME}: {e}', file=sys.stderr)
        return 2
    print(text(out) if as_text else json.dumps(out, indent=1, sort_keys=True))
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
