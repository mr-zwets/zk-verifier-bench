#!/usr/bin/env python3
"""whir_bits.py: Johnson-regime round-by-round security & byte/CashVM calculator for WHIR (+ Multilinear Zerocheck).

STATUS: EXPERIMENTAL, UNREVIEWED (per stark/RULES.md section 7: "WHIR, STIR or another field
needs a reviewed calculator module first. Until then the row shows 'no calculator'.").
This module does NOT alter `stark/calc/stark_bits.py` or any fixed-proof leaderboard scoring.
EVERY FIGURE IS CALCULATED, NOT PROVED.

Usage:
  python3 stark/calc/whir_bits.py --system <in.json> [--floor 128] [--pow-cap 28] [--text]
  python3 stark/calc/whir_bits.py --demo             [--text]
  python3 stark/calc/whir_bits.py --version

Theorems implemented (published, proven):
  [BCIKS20] Ben-Sasson, Carmon, Ishai, Kopparty, Saraf, "Proximity Gaps for Reed-Solomon Codes",
            ePrint 2020/654: Thm 1.2, 7.2, 7.4 (Johnson-regime proximity gaps for lines & parameterized curves).
  [ACFY25]  Arnon, Chiesa, Fenzi, Yogev, "WHIR: Reed-Solomon Proximity Testing with Super-Fast Verification",
            Eurocrypt 2025 / ePrint 2024/1586: Thm 4.8 (MCA), Thm 5.1 & 5.6 (RBR soundness of WHIR),
            Lemma 5.3 (OOD sampling), Lemma 5.4/5.5 (shift queries & constraint combination).
  [BGKTTZ]  Block, Garreta, Katz, Thaler, Tiwari, Zajac, ePrint 2023/1071: Cor. 5 (Merkle/RO digest term).

Sensitivity columns (shown, never ranked):
  - DKT26 (ePrint 2026/2056 Thm 5.12) tighter Johnson-regime line count C = 8 N (m+1/2)^3 / (3 rho).
  - Unique decoding regime delta = (1 - rho)/2.

Standard library only. Python 3.9 or later.
"""
import json
import math
import sys
from dataclasses import dataclass
from itertools import product
from typing import Dict, List, Optional, Tuple

VERSION = '0.4.0-draft'
NAME = 'whir_bits'
STATUS = 'experimental, unreviewed'
RESTS_ON = 'published theorems only ([BCIKS20] Thm 7.4 + [ACFY25] Thm 4.8/5.1/5.6/Lem 5.3/5.5); experimental, unreviewed calculator'
POW_CAP_DEFAULT = 28
DIGEST_FLOOR_BYTES = {128: 32, 100: 25}
M_RANGE = tuple(range(3, 25))

lg = math.log2

# Supported base fields: (prime p, bytes per base element, name)
FIELDS = {
    'goldilocks': (2**64 - 2**32 + 1, 8, 'Goldilocks (2^64 - 2^32 + 1)'),
    'koalabear':  (2**31 - 2**24 + 1, 4, 'KoalaBear (2^31 - 2^24 + 1)'),
    'babybear':   (2**31 - 2**27 + 1, 4, 'BabyBear (2^31 - 2^27 + 1)'),
    'm31':        (2**31 - 1,         4, 'Mersenne-31 (2^31 - 1)'),
}

ACCEPTED_THEOREMS = {
    'outer_ali_batch':     '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (AIR constraint batch)',
    'outer_zerocheck_tau': '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (zerocheck eq_tau)',
    'outer_zerocheck_sc':  '[ACFY25] Thm 5.1 list-size union bound + Sumcheck (Lund et al.)',
    'outer_shift_beta':    '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (shift column batch)',
    'outer_shift_sc':      '[ACFY25] Thm 5.1 list-size union bound + Sumcheck (Lund et al.)',
    'outer_eval_batch':    '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (column eval batch)',
    'outer_eta_batch':     '[ACFY25] Thm 5.1 list-size union bound + Schwartz-Zippel (multi-claim eta batch)',
    'zk_blind':            '[BCIKS20] Thm 7.4 (Johnson-regime proximity gap for 2-word lines)',
    'fold_pg':             '[BCIKS20] Thm 7.4 + [ACFY25] Thm 4.8 / 5.1 (Johnson-regime MCA for binary folds)',
    'sumcheck':            '[ACFY25] Thm 5.1 (WHIR internal degree-2 sumcheck)',
    'final_sumcheck':      'Sumcheck (Lund et al., explicit final polynomial, L = 1)',
    'query':               '[ACFY25] Thm 5.1 / 5.6 (Johnson-regime query soundness)',
    'ood':                 '[ACFY25] Lemma 5.3 (OOD sampling uniqueness over Johnson list)',
    'combine':             '[ACFY25] Lemma 5.5 (CRS constraint combination)',
    'digest':              '[BGKTTZ] Cor. 5',
}


class Refused(Exception):
    pass


class BadInput(Exception):
    pass


# ===================================================================== Core coding-theory primitives (matching stark_bits.py)
def list_size_jb(mu: int, rho: float, N: int) -> float:
    """Conservative Johnson list size bound matching [ADK] Thm 2 / [BCIKS20]: L = mu / (rho - 2*mu/N)."""
    denom = rho - 2.0 * mu / N
    if denom <= 0:
        return float('inf')
    return mu / denom


def A0(mu: int, rho: float, N: int, lq: float) -> float:
    """[BCIKS20] Thm 7.4 line proximity gap first term: (mu+1/2)^7 * N^2 / (3 * rho^(3/2) * q), as log2."""
    return 7.0 * lg(mu + 0.5) + 2.0 * lg(N) - lg(3.0) - 1.5 * lg(rho) - lq


def B1(mu: int, rho: float, N: int, lq: float) -> float:
    """[BCIKS20] Thm 7.2/7.4 second term: (2*mu+1)*(N+1) / (sqrt(rho) * q), as log2."""
    return lg(2 * mu + 1) + lg(N + 1) - 0.5 * lg(rho) - lq


def dkt_line_log2(mu: int, rho: float, N: int) -> float:
    """SENSITIVITY ONLY (DKT26 ePrint 2026/2056 Thm 5.12): log2(8 * N * (mu+1/2)^3 / (3 * rho))."""
    return 3.0 + lg(N) + 3.0 * lg(mu + 0.5) - lg(3.0) - lg(rho)


def ladd(*xs: float) -> float:
    mx = max(xs)
    return mx + lg(sum(2.0 ** (x - mx) for x in xs))


def digest_bits(h: int, strict: bool = False) -> float:
    return 4.0 * h - (0.5 * lg(3.0) if strict else 0.0)


# ===================================================================== Merkle multiproof expectation (exact occupancy)
def exp_siblings(Q: int, d: int, cap: int = 0) -> float:
    """Expected sibling digests in a pruned Merkle multiproof for Q uniform indices in a tree of height d with cap."""
    if d <= cap or Q <= 0:
        return 0.0
    tot = 0.0
    for l in range(d - cap):
        N = 2 ** (d - l)
        P = N // 2
        occ = N * (1.0 - (1.0 - 1.0 / N) ** Q)
        occp = P * (1.0 - (1.0 - 1.0 / P) ** Q)
        tot += 2.0 * occp - occ
    return tot


def exp_nodes(Q: int, d: int, cap: int = 0) -> float:
    """Expected 2-to-1 SHA-256 node compressions in a pruned multiproof."""
    if d <= cap or Q <= 0:
        return 0.0
    tot = 0.0
    for l in range(d - cap):
        P = 2 ** (d - l - 1)
        tot += P * (1.0 - (1.0 - 1.0 / P) ** Q)
    return tot


# ===================================================================== WHIR + Outer Multilinear AIR Spec
@dataclass
class OuterAirSpec:
    """Outer multilinear AIR reduced to a single WHIR CRS evaluation claim via Zerocheck + Shift Sumcheck."""
    name: str = 'M1-multilinear'
    log_rows: int = 10            # 2^10 = 1024 rows
    width: int = 16               # 16 main columns (s0..s7, u0..u7; z is analytic eq((0..0), slot_bits))
    next_cols: int = 8            # s0..s7 need next-row evaluations
    num_constraints: int = 51     # M1 multilinear constraint count (analytic z elimination, PROD_128)
    max_deg: int = 4              # M1 AIR max degree (Zerocheck univariate degree = max_deg + 1 = 5)
    has_shift: bool = True        # needs 10-round Shift Sumcheck for next-row values
    public_values: int = 12       # ROOT[4], NF[4], CTX[4]
    zk_mask_sumcheck: bool = True # Libra/VEIL ZK masking polynomial for outer sumchecks


@dataclass
class WhirParams:
    """Complete WHIR protocol parameters for one committed multilinear polynomial (with optional ZK)."""
    name: str
    field: str = 'goldilocks'
    D: int = 3                                # extension degree
    m0: int = 15                              # log2(number of coefficients) of committed MLE (14 raw -> 15 w/ ZK doubling)
    log_inv_rate_0: int = 9                   # starting log2(1 / rho_0); N_0 = 2^(m0 + log_inv_rate_0)
    fold_factors: Tuple[int, ...] = (5, 3)    # (k_0, ..., k_M): k_0..k_{M-1} commit next oracle; k_M folds to final poly
    domain_shrink: Tuple[int, ...] = (1,)     # s_dom_i for i = 0..M-1: log2(|L_i| / |L_{i+1}|), standard WHIR = 1
    ood_samples: Tuple[int, ...] = (1,)       # s_i OOD points per intermediate commit i = 0..M-1
    queries: Tuple[int, ...] = (23, 16)       # t_i queries per tree i = 0..M
    fold_pow: Tuple[int, ...] = (27, 28)      # PoW bits per folding sumcheck round (aligned with PROD_128)
    ood_pow: Tuple[int, ...] = (0,)           # PoW bits before OOD sampling (length M)
    query_pow: Tuple[int, ...] = (28, 28)     # PoW bits before each round's shift/final queries (length M+1)
    comb_pow: Tuple[int, ...] = (0,)          # PoW bits before gamma combination (length M)
    caps: Tuple[int, ...] = (0, 0)            # Merkle cap height per tree (length M+1)
    zk: bool = True                           # zero-knowledge enabled (requires B1-B3 structural flags + >=128-bit salt)
    row_blinding_var: bool = True             # B2 guard: row-blinding variable blinds outer Zerocheck/Shift evaluations
    zk_blinding_poly: bool = True             # B1 guard: full D-wide additive companion blinding MLE in Tree 0
    folded_selector_lsb: bool = False         # B1 alt guard (whir-m1-v2): witness/randomizer selector X_0 folded at R0 step 0 + block-spread Libra
    whir_fold_libra_mask: bool = True         # B3 guard: dedicated fresh Libra mask (or folded X_0 randomizers) for WHIR R0/R1/Final sumchecks
    salt_bytes: int = 16                      # 128-bit Merkle leaf salt when zk=True
    digest_bytes: int = 32                    # SHA-256 digest bytes
    multifold_conservative: bool = False      # if True, charge (2^k_i - 1) curve factor on single-shot folding


def whir_geometry(w: WhirParams) -> List[Dict]:
    """Compute exact per-round variables m_i, log-inverse-rate ell_i, domain log_N_i, tree height, etc."""
    num_rounds = len(w.fold_factors)
    assert len(w.queries) == num_rounds
    assert len(w.fold_pow) == num_rounds
    assert len(w.query_pow) == num_rounds
    assert len(w.caps) == num_rounds
    assert len(w.domain_shrink) == num_rounds - 1
    assert len(w.ood_samples) == num_rounds - 1
    assert len(w.ood_pow) == num_rounds - 1
    assert len(w.comb_pow) == num_rounds - 1

    rounds = []
    m = w.m0
    ell = w.log_inv_rate_0
    for i in range(num_rounds):
        k = w.fold_factors[i]
        log_N = m + ell
        tree_h = log_N - k
        if m - k < 0 or tree_h < 0:
            raise Refused(f'round {i}: invalid geometry m={m}, ell={ell}, k={k}')
        is_final = (i == num_rounds - 1)
        m_next = m - k
        if not is_final:
            s_dom = w.domain_shrink[i]
            log_N_next = log_N - s_dom
            ell_next = log_N_next - m_next
            if ell_next < ell:
                raise Refused(f'round {i}: rate did not decrease (ell={ell} -> ell_next={ell_next})')
        else:
            s_dom = 0
            log_N_next = 0
            ell_next = 0
        rounds.append(dict(
            i=i, is_final=is_final,
            m=m, ell=ell, rho=2.0 ** (-ell),
            log_N=log_N, N=2 ** log_N,
            k=k, leaf_elems=2 ** k,
            tree_h=tree_h, num_leaves=2 ** tree_h,
            cap=w.caps[i],
            t=w.queries[i],
            s_ood=0 if is_final else w.ood_samples[i],
            m_next=m_next, ell_next=ell_next, log_N_next=log_N_next,
            fold_pow=w.fold_pow[i],
            ood_pow=0 if is_final else w.ood_pow[i],
            query_pow=w.query_pow[i],
            comb_pow=0 if is_final else w.comb_pow[i],
        ))
        m, ell = m_next, ell_next
    return rounds


def prover_ram_mb(w: WhirParams) -> float:
    """Conservative peak prover RAM estimate in MB (FFT buffers + codeword + Merkle tree + 1.5x WASM/Rust overhead)."""
    _, base_B, _ = FIELDS[w.field]
    ext_B = base_B * w.D
    geom = whir_geometry(w)
    g0 = geom[0]
    mult0 = 1 + (w.D if (w.zk and w.zk_blinding_poly) else 0)
    r0_bytes = 3 * g0['N'] * base_B * mult0 + 2 * g0['num_leaves'] * w.digest_bytes
    r1_bytes = 0
    if len(geom) > 1:
        g1 = geom[1]
        r1_bytes = 2 * g1['N'] * ext_B + 2 * g1['num_leaves'] * w.digest_bytes
    return round(1.5 * (r0_bytes + r1_bytes) / (1024.0 * 1024.0), 1)


def evaluate_round_soundness(w: WhirParams, air: Optional[OuterAirSpec], mus: List[int],
                             regime: str = 'johnson') -> Dict[str, float]:
    """Evaluate every single round-by-round soundness term (in bits) for given Johnson slack params mus[0..M]."""
    p, _, _ = FIELDS[w.field]
    lq = w.D * lg(p)
    geom = whir_geometry(w)
    terms: Dict[str, float] = {}

    L = []
    for g, mu in zip(geom, mus):
        if regime == 'unique':
            L.append(1.0)
        elif regime == 'dkt26':
            L.append((mu + 0.5) / math.sqrt(g['rho']))
        else:
            L.append(list_size_jb(mu, g['rho'], g['N']))

    if air is not None:
        terms['outer_ali_batch'] = lq - lg(L[0] * max(air.num_constraints - 1, 1))
        terms['outer_zerocheck_tau'] = lq - lg(L[0] * max(air.log_rows, 1))
        terms['outer_zerocheck_sc'] = lq - lg(L[0] * (air.max_deg + 1))
        if air.has_shift:
            terms['outer_shift_beta'] = lq - lg(L[0] * max(air.next_cols - 1, 1))
            terms['outer_shift_sc'] = lq - lg(L[0] * 2)
        n_claims = air.width + (air.next_cols if air.has_shift else 0)
        terms['outer_eval_batch'] = lq - lg(L[0] * max(n_claims - 1, 1))
        n_eta = (2
                 + (2 if air.has_shift else 0)
                 + (2 if (w.zk and air.zk_mask_sumcheck and air.has_shift) else (1 if (w.zk and air.zk_mask_sumcheck) else 0))
                 + (1 if (w.zk and w.whir_fold_libra_mask) else 0))
        terms['outer_eta_batch'] = lq - lg(L[0] * max(n_eta - 1, 1))

    if w.zk and w.zk_blinding_poly:
        g0, mu0 = geom[0], mus[0]
        if regime == 'unique':
            terms['r0_zk_blind'] = lq - lg(g0['N'])
        elif regime == 'dkt26':
            terms['r0_zk_blind'] = lq - dkt_line_log2(mu0, g0['rho'], g0['N'])
        else:
            a0 = A0(mu0, g0['rho'], g0['N'], lq)
            b1 = B1(mu0, g0['rho'], g0['N'], lq)
            terms['r0_zk_blind'] = -ladd(a0, b1) + g0['fold_pow']

    for i, (g, mu) in enumerate(zip(geom, mus)):
        rho, N, k = g['rho'], g['N'], g['k']

        if regime == 'unique':
            terms[f'r{i}_fold_pg'] = -(lg(N // 2) - lq) + g['fold_pow']
        elif regime == 'dkt26':
            c1 = dkt_line_log2(mu, rho, N // 2) - lq
            mult = lg(max(2**k - 1, 1)) if w.multifold_conservative else 0.0
            terms[f'r{i}_fold_pg'] = -(c1 + mult) + g['fold_pow']
        else:
            a0_j1 = A0(mu, rho, N // 2, lq)
            b1_j1 = B1(mu, rho, N // 2, lq)
            if w.multifold_conservative:
                coef = lg(max(2**k - 1, 1))
                terms[f'r{i}_fold_pg'] = -ladd(coef + a0_j1, coef + b1_j1) + g['fold_pow']
            else:
                terms[f'r{i}_fold_pg'] = -ladd(a0_j1, b1_j1) + g['fold_pow']

        terms[f'r{i}_sumcheck'] = lq - lg(L[i] * 2.0)

        if regime == 'unique':
            theta = (1.0 + rho) / 2.0
        else:
            theta = math.sqrt(rho) * (1.0 + 1.0 / (2.0 * mu))
        if theta >= 1.0:
            terms[f'r{i}_query'] = 0.0
        else:
            terms[f'r{i}_query'] = -g['t'] * lg(theta) + g['query_pow']

        if not g['is_final']:
            L_next = L[i + 1]
            m_next = g['m_next']
            s_ood = g['s_ood']
            if s_ood > 0 and L_next > 1.0:
                ood_err_log2 = lg(0.5 * L_next * (L_next - 1.0)) + s_ood * (m_next - lq)
                terms[f'r{i}_ood'] = -ood_err_log2 + g['ood_pow']
            elif s_ood > 0:
                terms[f'r{i}_ood'] = lq + g['ood_pow']
            else:
                terms[f'r{i}_ood'] = 0.0 if L_next > 1.0 else lq

            n_comb = s_ood + g['t']
            terms[f'r{i}_combine'] = lq - lg(L_next * max(n_comb, 1)) + g['comb_pow']

    m_final = geom[-1]['m_next']
    if m_final > 0:
        # Explicit final polynomial is sent in the clear -> L = 1, degree-2 per-round sumcheck error 2 / |F_ext|
        terms['final_sumcheck'] = lq - lg(2.0)

    return terms


def optimize_soundness(w: WhirParams, air: Optional[OuterAirSpec] = None, regime: str = 'johnson') -> Dict:
    """Optimize Johnson slack parameters mu_i independently per round."""
    geom = whir_geometry(w)
    num_rounds = len(geom)

    if regime == 'unique':
        mus = [3] * num_rounds
        terms = evaluate_round_soundness(w, air, mus, regime='unique')
    else:
        mus = [6] * num_rounds
        if num_rounds <= 2:
            best_val = -1e9
            best_mus = list(mus)
            for cand in product(M_RANGE, repeat=num_rounds):
                if any(g['rho'] - 2.0 * mu / g['N'] <= 0 for g, mu in zip(geom, cand)):
                    continue
                t = evaluate_round_soundness(w, air, list(cand), regime=regime)
                v = min(t.values())
                if v > best_val:
                    best_val = v
                    best_mus = list(cand)
            mus = best_mus
        else:
            for _ in range(3):
                for idx in range(num_rounds):
                    best_mu, best_v = mus[idx], -1e9
                    for mu in M_RANGE:
                        if geom[idx]['rho'] - 2.0 * mu / geom[idx]['N'] <= 0:
                            continue
                        cand = list(mus)
                        cand[idx] = mu
                        v = min(evaluate_round_soundness(w, air, cand, regime=regime).values())
                        if v > best_v:
                            best_v, best_mu = v, mu
                    mus[idx] = best_mu
        terms = evaluate_round_soundness(w, air, mus, regime=regime)

    lam_iop = min(terms.values())
    binding = min(terms, key=terms.get)
    h = w.digest_bytes
    return dict(
        regime=regime,
        mus=mus,
        rounds={k: round(v, 2) for k, v in terms.items()},
        lam_iop=round(lam_iop, 2),
        lam_iop_exact=lam_iop,
        binding=binding,
        lam=round(min(lam_iop, digest_bits(h)), 2),
        lam_strict=round(min(lam_iop, digest_bits(h, strict=True)), 2),
    )


# ===================================================================== Exact Proof Byte Model
def whir_proof_bytes(w: WhirParams, air: Optional[OuterAirSpec] = None, pruned: bool = True) -> Dict:
    """Exact byte breakdown of a WHIR (+ Multilinear Zerocheck) proof with SHA-256."""
    _, base_B, _ = FIELDS[w.field]
    ext_B = base_B * w.D
    geom = whir_geometry(w)
    b: Dict[str, float] = {}

    if air is not None:
        zc_bytes = air.log_rows * (air.max_deg + 1) * ext_B
        sh_bytes = (air.log_rows * 2 * ext_B) if air.has_shift else 0
        eval_bytes = (air.width + (air.next_cols if air.has_shift else 0)) * ext_B
        # Exact outer ZK & shift scalars:
        #   sigma_shift (1 EF when has_shift) + Libra outer masks (h_zc, v_g_zc = 2 EFs; h_sh, v_g_sh = +2 EFs when has_shift).
        #   For M1 (has_shift=True, zk=True, zk_mask_sumcheck=True): 5 * 24 = 120 B (+40 B vs old 32+48=80 B estimate).
        shift_scalar_bytes = ext_B if air.has_shift else 0
        outer_libra_bytes = ((4 if air.has_shift else 2) * ext_B) if (w.zk and air.zk_mask_sumcheck) else 0
        zk_sc_bytes = shift_scalar_bytes + outer_libra_bytes
        b['outer_zerocheck'] = zc_bytes
        b['outer_shift_sc'] = sh_bytes
        b['outer_evals'] = eval_bytes
        b['outer_zk_mask'] = zk_sc_bytes
    else:
        b['outer_zerocheck'] = 0
        b['outer_shift_sc'] = 0
        b['outer_evals'] = 0
        b['outer_zk_mask'] = 0

    m_final = geom[-1]['m_next']
    b['roots'] = sum((2 ** g['cap']) * w.digest_bytes for g in geom)
    # Companion blinding MLE evaluation claim sigma_g (1 EF when zk_blinding_poly=True)
    b['zk_blind_eval'] = ext_B if (w.zk and w.zk_blinding_poly) else 0
    # Dedicated fresh Libra mask scalars (h_whir, v_g_whir = 2 EFs) for WHIR R0/R1/Final sumchecks
    b['whir_zk_mask'] = (2 * ext_B) if (w.zk and w.whir_fold_libra_mask) else 0
    b['whir_sumchecks'] = sum(g['k'] * 2 * ext_B for g in geom)
    # Final m_final-round degree-2 sumcheck on explicit a_final (m_final * 2 * ext_B; 7 * 48 = 336 B for m_final=7)
    b['final_sumcheck'] = m_final * 2 * ext_B
    b['ood_values'] = sum(g['s_ood'] * ext_B for g in geom)

    n_pows = 0
    for g in geom:
        if g['fold_pow'] > 0:
            n_pows += 1 if w.multifold_conservative else g['k']
        if g['ood_pow'] > 0:
            n_pows += 1
        if g['query_pow'] > 0:
            n_pows += 1
        if g['comb_pow'] > 0:
            n_pows += 1
    b['pow_witnesses'] = 8 * n_pows

    b['final_poly'] = (2 ** m_final) * ext_B

    leaves_total = 0
    salts_total = 0
    sibs_total = 0.0
    per_tree = []

    for g in geom:
        i = g['i']
        if i == 0:
            elem_B = base_B * (1 + (w.D if (w.zk and w.zk_blinding_poly) else 0))
        else:
            elem_B = ext_B
        leaf_B = g['leaf_elems'] * elem_B
        salt_B = w.salt_bytes if w.zk else 0
        t = g['t']
        if pruned:
            sibs = exp_siblings(t, g['tree_h'], g['cap'])
        else:
            sibs = t * max(g['tree_h'] - g['cap'], 0)
        tree_leaves = t * leaf_B
        tree_salts = t * salt_B
        tree_sibs = sibs * w.digest_bytes
        leaves_total += tree_leaves
        salts_total += tree_salts
        sibs_total += tree_sibs
        per_tree.append(dict(
            tree=i, tree_h=g['tree_h'], cap=g['cap'], queries=t,
            leaf_B=leaf_B, salt_B=salt_B,
            leaves_B=tree_leaves, salts_B=tree_salts,
            exp_siblings=round(sibs, 1), siblings_B=round(tree_sibs),
            tree_total_B=round(tree_leaves + tree_salts + tree_sibs),
        ))

    b['leaves'] = leaves_total
    b['salts'] = salts_total
    b['siblings'] = round(sibs_total)
    b['counts'] = 2 * len(geom)
    b['total'] = round(sum(b.values()))
    b['m_final'] = m_final
    b['per_tree'] = per_tree
    return b


# ===================================================================== CashVM Op-Cost & BCH-2026 Input Model
CASHVM_COSTS = {
    'goldilocks': {
        'base_mul': 569,
        'base_add': 425,
        'ext_mul_by_degree': {2: 3657, 3: 7449},
        'ext_mul_const_by_degree': {2: 3000, 3: 5853},
        'ext_x_base_by_degree': {2: 1950, 3: 2896},
        'ext_add_by_degree': {2: 1364, 3: 1632},
        'fold_pair_by_degree': {3: 13093},
        'final_poly_32': 55200,
        'final_poly_64': 88600,
        'final_poly_128': 154900,
        'final_poly_256': 268100,
    },
    'koalabear': {
        'base_mul': 376,
        'base_add': 339,
        'ext_mul_by_degree': {4: 11783, 5: 19000, 6: 24500},
        'ext_mul_const_by_degree': {4: 9500, 5: 15000, 6: 19500},
        'ext_x_base_by_degree': {4: 2600, 5: 3250, 6: 3900},
        'ext_add_by_degree': {4: 3031, 5: 3803, 6: 4600},
        'fold_pair_by_degree': {4: 19500, 5: 29500, 6: 38000},
        'final_poly_32': 85000,
        'final_poly_64': 140000,
        'final_poly_128': 250000,
        'final_poly_256': 440000,
    },
    'babybear': {
        'base_mul': 376,
        'base_add': 339,
        'ext_mul_by_degree': {4: 11783, 5: 18072, 6: 23500},
        'ext_mul_const_by_degree': {4: 9500, 5: 14500, 6: 18800},
        'ext_x_base_by_degree': {4: 2600, 5: 3250, 6: 3900},
        'ext_add_by_degree': {4: 3031, 5: 3803, 6: 4600},
        'fold_pair_by_degree': {4: 19500, 5: 28000, 6: 36500},
        'final_poly_32': 82000,
        'final_poly_64': 135000,
        'final_poly_128': 240000,
        'final_poly_256': 420000,
    },
    'm31': {
        'base_mul': 375,
        'base_add': 340,
        'ext_mul_by_degree': {4: 15076, 5: 19500, 6: 25500},
        'ext_mul_const_by_degree': {4: 12000, 5: 15500, 6: 20500},
        'ext_x_base_by_degree': {4: 2600, 5: 3250, 6: 3900},
        'ext_add_by_degree': {4: 3033, 5: 3803, 6: 4600},
        'fold_pair_by_degree': {4: 24500, 5: 31000, 6: 40000},
        'final_poly_32': 90000,
        'final_poly_64': 148000,
        'final_poly_128': 265000,
        'final_poly_256': 470000,
    },
}


def whir_cashvm_opcost(w: WhirParams, air: Optional[OuterAirSpec] = None, pruned: bool = True) -> Dict:
    """Estimate exact CashVM standard op-cost and SHA-256 hash iterations for WHIR verification."""
    fc = CASHVM_COSTS[w.field]
    _, base_B, _ = FIELDS[w.field]
    ext_B = base_B * w.D
    ext_mul = fc['ext_mul_by_degree'][w.D]
    ext_add = fc['ext_add_by_degree'][w.D]
    ext_x_base = fc['ext_x_base_by_degree'][w.D]
    fold_pair = fc['fold_pair_by_degree'].get(w.D, int(ext_mul * 1.75))
    geom = whir_geometry(w)

    op_transcript = 180_000
    iters_transcript = 180

    op_outer = 0
    if air is not None:
        op_zc = air.log_rows * ((air.max_deg + 1) * ext_mul + (air.max_deg + 2) * ext_add)
        op_sh = (air.log_rows * (3 * ext_mul + 4 * ext_add)) if air.has_shift else 0
        op_air = 95 * ext_mul + 140 * ext_add + 350 * fc['base_mul']
        op_outer = op_zc + op_sh + op_air

    m_final = geom[-1]['m_next']
    op_whir_sc = (sum(g['k'] for g in geom) + m_final) * (3 * ext_mul + 4 * ext_add)

    op_weight_eval = 55 * ext_mul
    for g in geom[:-1]:
        m_next = g['m_next']
        per_shift = m_next * (fc['base_mul'] + ext_x_base + ext_mul + ext_add)
        per_ood = m_next * (2 * ext_mul + ext_add)
        op_weight_eval += g['t'] * per_shift + g['s_ood'] * per_ood

    op_final_sc_check = (2 ** m_final) * (ext_mul + ext_add)

    fixed_op = op_transcript + op_outer + op_whir_sc + op_weight_eval + op_final_sc_check

    per_tree_ops = []
    total_sha_iters = iters_transcript
    for g in geom:
        i = g['i']
        t = g['t']
        k = g['k']
        leaf_elems = g['leaf_elems']
        if i == 0:
            elem_B = base_B * (1 + (w.D if (w.zk and w.zk_blinding_poly) else 0))
        else:
            elem_B = ext_B
        leaf_B = leaf_elems * elem_B + (w.salt_bytes if w.zk else 0)
        leaf_sha_blocks = math.ceil((leaf_B + 9) / 64)

        n_base_vals = leaf_elems * (1 if (i == 0 and not (w.zk and w.zk_blinding_poly)) else w.D)
        op_leaf_parse = t * (n_base_vals * 820 + leaf_sha_blocks * 420)
        iters_leaves = t * leaf_sha_blocks

        op_dom = t * 10_500

        if pruned:
            nodes = exp_nodes(t, g['tree_h'], g['cap'])
            op_merkle = nodes * 5_103
            iters_merkle = nodes * 2
        else:
            levels = t * max(g['tree_h'] - g['cap'], 0)
            op_merkle = levels * 1_938
            iters_merkle = levels * 2

        if i == 0 and not (w.zk and w.zk_blinding_poly):
            op_fold_one = (2 ** (k - 1)) * (ext_x_base + ext_add + 800) + (2 ** (k - 1) - 1) * fold_pair
        else:
            op_fold_one = (2 ** k - 1) * fold_pair
        op_fold = t * op_fold_one

        op_final_eval = 0
        if g['is_final']:
            fp_len = 2 ** m_final
            if fp_len <= 32:
                per_fp = fc['final_poly_32'] * (fp_len / 32.0)
            elif fp_len <= 64:
                per_fp = fc['final_poly_64'] * (fp_len / 64.0)
            elif fp_len <= 128:
                per_fp = fc['final_poly_128'] * (fp_len / 128.0)
            else:
                per_fp = fc['final_poly_256'] * (fp_len / 256.0)
            op_final_eval = t * per_fp

        tree_op = op_leaf_parse + op_dom + op_merkle + op_fold + op_final_eval
        tree_iters = iters_leaves + iters_merkle
        total_sha_iters += tree_iters
        per_tree_ops.append(dict(
            tree=i, op_leaf_parse=round(op_leaf_parse), op_dom=round(op_dom),
            op_merkle=round(op_merkle), op_fold=round(op_fold),
            op_final_eval=round(op_final_eval),
            tree_op=round(tree_op), sha_iters=round(tree_iters),
        ))

    total_op = round(fixed_op + sum(x['tree_op'] for x in per_tree_ops))
    return dict(
        fixed_op=round(fixed_op),
        op_transcript=round(op_transcript),
        op_outer=round(op_outer),
        op_whir_sc=round(op_whir_sc),
        op_weight_eval=round(op_weight_eval),
        op_final_sc_check=round(op_final_sc_check),
        per_tree=per_tree_ops,
        total_op=total_op,
        total_sha_iters=round(total_sha_iters),
    )


def bch2026_tx_plan(w: WhirParams, air: Optional[OuterAirSpec] = None) -> Dict:
    """Pack a WHIR proof into 1 BCH-2026 transaction (<=10,000 B unlocking/input, op-cost <= (41+unlock)*800)."""
    pb = whir_proof_bytes(w, air, pruned=True)
    oc = whir_cashvm_opcost(w, air, pruned=True)

    code_bytes = 5_800
    loader_B = 240
    per_input_overhead_op = 220_000
    max_unlock = 9_900

    fc = CASHVM_COSTS[w.field]
    ext_mul = fc['ext_mul_by_degree'][w.D]
    ext_add = fc['ext_add_by_degree'][w.D]
    ext_x_base = fc['ext_x_base_by_degree'][w.D]
    geom = whir_geometry(w)

    shift_w_per_tree = []
    for g in geom:
        if g['is_final']:
            shift_w_per_tree.append(0)
        else:
            m_next = g['m_next']
            shift_w_per_tree.append(g['t'] * m_next * (fc['base_mul'] + ext_x_base + ext_mul + ext_add))

    inputs = []
    head_data = (pb['outer_zerocheck'] + pb['outer_shift_sc'] + pb['outer_evals'] + pb['outer_zk_mask'] +
                 pb['roots'] + pb['zk_blind_eval'] + pb['whir_zk_mask'] + pb['whir_sumchecks'] +
                 pb['final_sumcheck'] + pb['ood_values'] + pb['pow_witnesses'] + pb['final_poly'] + pb['counts'])
    head_unlock = head_data + loader_B + 350
    head_op_balanced = oc['fixed_op'] + 50_000 - sum(shift_w_per_tree)

    if head_unlock + code_bytes <= max_unlock and head_op_balanced + 100_000 <= (41 + head_unlock + code_bytes) * 800:
        u_hc = head_unlock + code_bytes
        op_hc = head_op_balanced + 80_000
        pad_hc = max(0, math.ceil(op_hc / 800) - 41 - u_hc)
        inputs.append(dict(
            role='HEAD+CODE', data_B=round(head_data + code_bytes), unlock_B=round(u_hc + pad_hc),
            pad_B=round(pad_hc), op_cost=round(op_hc),
            op_pct=round(100.0 * op_hc / ((41 + u_hc + pad_hc) * 800), 1),
        ))
    else:
        pad_head = max(0, math.ceil(head_op_balanced / 800) - 41 - head_unlock)
        inputs.append(dict(
            role='HEAD', data_B=round(head_data), unlock_B=round(head_unlock + pad_head),
            pad_B=round(pad_head), op_cost=round(head_op_balanced),
            op_pct=round(100.0 * head_op_balanced / ((41 + head_unlock + pad_head) * 800), 1),
        ))
        inputs.append(dict(
            role='CODE', data_B=code_bytes, unlock_B=code_bytes + 120,
            pad_B=0, op_cost=120_000,
            op_pct=round(100.0 * 120_000 / ((41 + code_bytes + 120) * 800), 1),
        ))

    for pt, po, sw in zip(pb['per_tree'], oc['per_tree'], shift_w_per_tree):
        i = pt['tree']
        g = geom[i]
        tot_op_i = po['tree_op'] + sw + per_input_overhead_op
        raw_unlock_1 = pt['tree_total_B'] + loader_B + 140
        if raw_unlock_1 <= max_unlock and tot_op_i <= (41 + max_unlock) * 800:
            pad_i = max(0, math.ceil(tot_op_i / 800) - 41 - raw_unlock_1)
            u_i = raw_unlock_1 + pad_i
            inputs.append(dict(
                role=f'TREE-{i}', data_B=pt['tree_total_B'], unlock_B=round(u_i),
                pad_B=round(pad_i), op_cost=round(tot_op_i),
                op_pct=round(100.0 * tot_op_i / ((41 + u_i) * 800), 1),
            ))
        else:
            k_split = max(2, math.ceil(raw_unlock_1 / (max_unlock - 900)), math.ceil(tot_op_i / 7_400_000))
            q_base = g['t'] // k_split
            q_rem = g['t'] % k_split
            for s_idx in range(k_split):
                qs = q_base + (1 if s_idx < q_rem else 0)
                sibs_s = exp_siblings(qs, g['tree_h'], g['cap'])
                nodes_s = exp_nodes(qs, g['tree_h'], g['cap'])
                data_s = round(qs * (pt['leaf_B'] + pt['salt_B']) + sibs_s * w.digest_bytes)
                frac = qs / g['t']
                op_s = round(frac * (po['op_leaf_parse'] + po['op_dom'] + po['op_fold'] + po['op_final_eval'] + sw)
                             + nodes_s * 5_103 + per_input_overhead_op)
                u_raw = data_s + loader_B + 140
                pad_s = max(0, math.ceil(op_s / 800) - 41 - u_raw)
                u_s = u_raw + pad_s
                inputs.append(dict(
                    role=f'TREE-{i}p{s_idx}', data_B=data_s, unlock_B=round(u_s),
                    pad_B=round(pad_s), op_cost=op_s,
                    op_pct=round(100.0 * op_s / ((41 + u_s) * 800), 1),
                ))

    n_in = len(inputs)
    tx_bytes = 10 + n_in * 41 + sum(x['unlock_B'] for x in inputs) + 350
    funding_bytes = n_in * 45
    score_bytes = tx_bytes + funding_bytes
    max_unlock_used = max(x['unlock_B'] for x in inputs)
    max_op_pct = max(x['op_pct'] for x in inputs)
    fits_bch2026 = (tx_bytes <= 100_000 and max_unlock_used <= 10_000 and max_op_pct <= 100.0)
    return dict(
        raw_proof_B=pb['total'],
        n_inputs=n_in,
        tx_bytes=tx_bytes,
        funding_bytes=funding_bytes,
        score_bytes=score_bytes,
        max_unlock_B=max_unlock_used,
        max_op_pct=max_op_pct,
        total_pad_B=sum(x['pad_B'] for x in inputs),
        total_op=oc['total_op'],
        total_sha_iters=oc['total_sha_iters'],
        prover_ram_MB=prover_ram_mb(w),
        fits_bch2026=fits_bch2026,
        inputs=inputs,
    )


def calculate(w: WhirParams, air: Optional[OuterAirSpec] = None, floor: int = 128, pow_cap: int = POW_CAP_DEFAULT) -> Dict:
    if floor not in DIGEST_FLOOR_BYTES:
        raise Refused(f'unsupported floor {floor}')
    if w.digest_bytes < DIGEST_FLOOR_BYTES[floor]:
        raise Refused(f'digest {w.digest_bytes} B < floor minimum {DIGEST_FLOOR_BYTES[floor]} B')
    if w.digest_bytes > 32:
        raise Refused(f'digest {w.digest_bytes} B > 32 B SHA-256 maximum')

    for site_name, vals in (('fold', w.fold_pow), ('ood', w.ood_pow), ('query', w.query_pow), ('comb', w.comb_pow)):
        for idx, bits in enumerate(vals):
            if bits > pow_cap:
                raise Refused(f'{bits} PoW bits at {site_name}[{idx}] exceeds cap {pow_cap}')

    jb = optimize_soundness(w, air, regime='johnson')
    dkt = optimize_soundness(w, air, regime='dkt26')
    uniq = optimize_soundness(w, air, regime='unique')
    pb = whir_proof_bytes(w, air, pruned=True)
    pb_unpruned = whir_proof_bytes(w, air, pruned=False)
    plan = bch2026_tx_plan(w, air)

    geom = whir_geometry(w)
    opened_f0 = geom[0]['t'] * geom[0]['leaf_elems']
    mask_dof = (2 ** (w.m0 - 1)) if w.zk else 0
    salt_bits = (8 * w.salt_bytes) if w.zk else 0
    b1_ok = (not w.zk) or bool(w.zk_blinding_poly) or (bool(w.folded_selector_lsb) and w.fold_factors[0] >= 1)
    b2_ok = (not w.zk) or (air is None) or bool(w.row_blinding_var)
    b3_ok = (not w.zk) or (bool(w.whir_fold_libra_mask) and ((air is None) or bool(air.zk_mask_sumcheck)))
    salt_ok = (not w.zk) or (salt_bits >= 128)
    hiding_budget_ok = (not w.zk) or (mask_dof >= 2 * (opened_f0 + 2 ** pb['m_final'] + 64))
    zk_ok = b1_ok and b2_ok and b3_ok and salt_ok and hiding_budget_ok

    lam_exact = min(jb['lam_iop_exact'], digest_bits(w.digest_bytes))
    failures = []
    if lam_exact < floor:
        failures.append(f'lambda {lam_exact:.2f} < floor {floor}')
    if w.zk:
        if not b1_ok:
            failures.append('ZK B1 unmitigated: zk_blinding_poly or folded_selector_lsb must be true to hide a_final')
        if not b2_ok:
            failures.append('ZK B2 unmitigated: row_blinding_var must be true (row-blinding variable required to hide outer evaluations)')
        if not b3_ok:
            failures.append('ZK B3 unmitigated: whir_fold_libra_mask and outer zk_mask_sumcheck must be true (fresh Libra mask required for WHIR sumchecks)')
        if not salt_ok:
            failures.append(f'ZK salt below 128-bit floor (salt_bits={salt_bits})')
        if not hiding_budget_ok:
            failures.append(f'ZK hiding budget failed (mask_dof={mask_dof}, opened_f0={opened_f0})')

    def theorem_for(rnd: str) -> str:
        if rnd in ACCEPTED_THEOREMS:
            return ACCEPTED_THEOREMS[rnd]
        for suffix in ('zk_blind', 'fold_pg', 'sumcheck', 'query', 'ood', 'combine'):
            if rnd.endswith(suffix):
                return ACCEPTED_THEOREMS[suffix]
        return 'unknown'

    pow_sites: Dict[str, int] = {}
    for g in geom:
        i = g['i']
        pow_sites[f'fold{i}'] = g['fold_pow']
        pow_sites[f'query{i}'] = g['query_pow']
        if not g['is_final']:
            pow_sites[f'ood{i}'] = g['ood_pow']
            pow_sites[f'combine{i}'] = g['comb_pow']

    zk_label = (
        'by construction (row-blinding + companion blinding MLE + WHIR Libra mask); formal simulator review pending'
        if (w.zk and zk_ok)
        else ('none' if not w.zk else 'UNMITIGATED ZK GAP (B1/B2/B3 or hiding budget failed)')
    )

    return dict(
        schema='whir-calc-v1',
        calculator=NAME,
        version=VERSION,
        status=STATUS,
        module='whir-crs',
        set=w.name,
        floor=floor,
        field=w.field,
        extensionDegree=w.D,
        lambdaIop=jb['lam_iop'],
        bindingRound=jb['binding'],
        mus=jb['mus'],
        m=max(jb['mus']),
        regime='Johnson (list decoding, BCIKS20 Thm 7.4 + ACFY25 Thm 5.1)',
        restsOn=RESTS_ON,
        rounds=jb['rounds'],
        theorems={k: theorem_for(k) for k in jb['rounds']} | {'digest': ACCEPTED_THEOREMS['digest']},
        **{'lambda': jb['lam']},
        digestBits=digest_bits(w.digest_bytes),
        strictDigest=jb['lam_strict'],
        preprintDKT26=dict(lambdaIop=dkt['lam_iop'], bindingRound=dkt['binding'], mus=dkt['mus']),
        uniqueDecoding=dict(lambdaIop=uniq['lam_iop'], bindingRound=uniq['binding']),
        quantum=dict(bits=round(8 * w.digest_bytes / 3, 2),
                     label='generic quantum collision search (BHT) on h-byte SHA-256 digest, 8h/3 bits'),
        pow=dict(capBitsPerSite=pow_cap, bitsPerSite=pow_sites),
        digest=dict(bytes=w.digest_bytes, hash='sha256', floorMinBytes=DIGEST_FLOOR_BYTES[floor]),
        inputs=dict(
            field=w.field, extensionDegree=w.D, m0=w.m0, logInvRate0=w.log_inv_rate_0,
            foldFactors=list(w.fold_factors), domainShrink=list(w.domain_shrink),
            oodSamples=list(w.ood_samples), queries=list(w.queries), caps=list(w.caps),
            digestBytes=w.digest_bytes, mFinal=pb['m_final'],
        ),
        zk=dict(
            declared='yes' if w.zk else 'no',
            label=zk_label,
            rowBlindingVar=w.row_blinding_var,
            blindingPoly=w.zk_blinding_poly,
            foldedSelectorLsb=w.folded_selector_lsb,
            whirFoldLibraMask=w.whir_fold_libra_mask,
            saltBits=salt_bits,
            maskDof=mask_dof,
            openedF0=opened_f0,
            checks=dict(
                b1CompanionBlinding=b1_ok,
                b2RowBlindingVar=b2_ok,
                b3WhirLibraMask=b3_ok,
                saltAtLeast128=salt_ok,
                hidingBudget=hiding_budget_ok,
            ),
            ok=zk_ok,
        ),
        proofBytesPruned=pb['total'],
        proofBytesUnpruned=pb_unpruned['total'],
        byteBreakdown=pb,
        bch2026=plan,
        meetsFloor=lam_exact >= floor,
        failures=failures,
    )


def load_system(path: str) -> Tuple[WhirParams, Optional[OuterAirSpec]]:
    try:
        with open(path) as fh:
            x = json.load(fh)
    except (OSError, ValueError) as e:
        raise BadInput(f'{path}: {e}')
    if x.get('schema') != 'whir-calc-input-v1':
        raise BadInput(f'{path}: expected schema "whir-calc-input-v1"')
    if x.get('module') != 'whir-crs':
        raise Refused(f'unsupported module {x.get("module")!r}')
    if x.get('field') not in FIELDS:
        raise Refused(f'unsupported field {x.get("field")!r}')
    if x.get('hash', 'sha256') != 'sha256':
        raise Refused(f'unsupported hash {x.get("hash")!r}: only sha256')
    wh = x['whir']
    zk_cfg = x.get('zk', {}) if isinstance(x.get('zk', {}), dict) else {}
    w = WhirParams(
        name=str(x.get('name', 'declared-whir')),
        field=x['field'],
        D=int(x['extensionDegree']),
        m0=int(wh['m0']),
        log_inv_rate_0=int(wh['logInvRate0']),
        fold_factors=tuple(wh['foldFactors']),
        domain_shrink=tuple(wh['domainShrink']),
        ood_samples=tuple(wh['oodSamples']),
        queries=tuple(wh['queries']),
        fold_pow=tuple(wh['powBits']['fold']),
        ood_pow=tuple(wh['powBits']['ood']),
        query_pow=tuple(wh['powBits']['query']),
        comb_pow=tuple(wh['powBits']['combine']),
        caps=tuple(wh.get('caps', [0] * len(wh['foldFactors']))),
        zk=bool(zk_cfg.get('declared', 'yes') == 'yes'),
        row_blinding_var=bool(zk_cfg.get('rowBlindingVar', zk_cfg.get('outerEvalBlinding', False))),
        zk_blinding_poly=bool(zk_cfg.get('blindingPoly', zk_cfg.get('zkBlindingPoly', False))),
        folded_selector_lsb=bool(zk_cfg.get('foldedSelectorLsb', False)),
        whir_fold_libra_mask=bool(zk_cfg.get('whirFoldLibraMask', zk_cfg.get('whirSumcheckMask', False))),
        salt_bytes=int(zk_cfg.get('saltBytes', 16)),
        digest_bytes=int(x.get('digestBytes', 32)),
        multifold_conservative=bool(wh.get('multifoldConservative', False)),
    )
    air = None
    if 'outerAir' in x and x['outerAir'] is not None:
        a = x['outerAir']
        air = OuterAirSpec(
            name=str(a.get('name', 'air')),
            log_rows=int(a['logRows']),
            width=int(a['width']),
            next_cols=int(a.get('nextCols', 0)),
            num_constraints=int(a['constraints']),
            max_deg=int(a['maxDegree']),
            has_shift=bool(a.get('hasShift', True)),
            public_values=int(a.get('publicValues', 12)),
            zk_mask_sumcheck=bool(a.get('zkMaskSumcheck', True)),
        )
    return w, air


def format_text(r: Dict) -> str:
    b = r['byteBreakdown']
    p = r['bch2026']
    lines = [
        f"{r['calculator']} {r['version']} ({r['status']}) | {r['set']} | {r['field']}^{r['extensionDegree']} | floor {r['floor']}",
        f"  lambda_IOP {r['lambdaIop']:.2f} (binding {r['bindingRound']}, mus={r['mus']}); lambda {r['lambda']:.2f} (strict {r['strictDigest']:.2f})",
        f"  sensitivity: DKT26 {r['preprintDKT26']['lambdaIop']:.2f} ({r['preprintDKT26']['bindingRound']}); unique {r['uniqueDecoding']['lambdaIop']:.2f}",
        f"  rounds: " + ", ".join(f"{k}={v:.2f}" for k, v in r['rounds'].items()),
        f"  proof bytes: pruned {r['proofBytesPruned']:,} B | unpruned {r['proofBytesUnpruned']:,} B | m_final={b['m_final']} (final_poly {b['final_poly']:,} B)",
        f"  parts: outer_zc {b['outer_zerocheck']} + shift {b['outer_shift_sc']} + evals {b['outer_evals']} + zk_sc {b['outer_zk_mask']} "
        f"| roots {b['roots']} + zk_blind {b['zk_blind_eval']} + whir_zk {b['whir_zk_mask']} + whir_sc {b['whir_sumchecks']} + final_sc {b['final_sumcheck']} + ood {b['ood_values']} + pow {b['pow_witnesses']} "
        f"| leaves {b['leaves']:,} + salts {b['salts']:,} + sibs {b['siblings']:,}",
        f"  BCH-2026: {p['n_inputs']} inputs, tx {p['tx_bytes']:,} B, score {p['score_bytes']:,} B, "
        f"max_unlock {p['max_unlock_B']:,} B, max_op {p['max_op_pct']}%, pad {p['total_pad_B']:,} B, "
        f"total_op {p['total_op']:,}, sha_iters {p['total_sha_iters']:,}, prover_ram ~{p['prover_ram_MB']} MB, fits={p['fits_bch2026']}",
        f"  inputs: " + " | ".join(f"{x['role']}({x['unlock_B']}B, {x['op_pct']}%)" for x in p['inputs']),
        f"  meetsFloor: {r['meetsFloor']}" + (f"  FAILURES: {r['failures']}" if r['failures'] else ""),
    ]
    return "\n".join(lines)


def main(argv: List[str]) -> int:
    args = list(argv)
    if '--version' in args:
        print(f'{NAME} {VERSION}')
        return 0
    as_text = '--text' in args
    if as_text:
        args.remove('--text')

    def opt(flag, default=None):
        if flag in args:
            i = args.index(flag)
            v = args[i + 1]
            del args[i:i + 2]
            return v
        return default

    floor = int(opt('--floor', '128'))
    pow_cap = int(opt('--pow-cap', str(POW_CAP_DEFAULT)))
    sys_path = opt('--system')

    try:
        if '--demo' in args or sys_path is None:
            w = WhirParams(name='WHIR-GL3-M1-lb9-k53')
            air = OuterAirSpec()
        else:
            w, air = load_system(sys_path)
        rep = calculate(w, air, floor=floor, pow_cap=pow_cap)
        print(format_text(rep) if as_text else json.dumps(rep, indent=1, sort_keys=True))
        return 0 if not rep['failures'] else 1
    except Refused as e:
        out = dict(schema='whir-calc-v1', calculator=NAME, version=VERSION, status=STATUS, refused=str(e))
        print(f'{NAME}: REFUSED: {e}' if as_text else json.dumps(out, indent=1))
        return 3
    except BadInput as e:
        print(f'{NAME}: {e}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
