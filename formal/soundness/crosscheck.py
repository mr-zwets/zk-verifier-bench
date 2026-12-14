#!/usr/bin/env python3
"""Cross-check Lean 4 exact rational error bounds against stark/calc/whir_bits.py,
stark/calc/stark_bits.py, and the committed score.json files."""

import json
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
BENCH_ROOT = HERE.parents[1]
sys.path.insert(0, str(BENCH_ROOT / "stark" / "calc"))

import stark_bits as sb
import whir_bits as wb


def exact_neg_log2(num_str: str, den_str: str) -> float:
    n = int(num_str)
    d = int(den_str)
    assert n > 0 and d > 0
    # Use integer bit-length scaling so huge ints never overflow float
    shift = d.bit_length() - n.bit_length()
    if shift >= 0:
        ratio = Fraction(n << shift, d)
        return shift - math.log2(float(ratio))
    else:
        ratio = Fraction(n, d << (-shift))
        return shift - math.log2(float(ratio))


def main() -> int:
    env = os.environ.copy()
    if Path("/tmp/lean4/bin").is_dir():
        env["PATH"] = f"/tmp/lean4/bin:{env.get('PATH', '')}"

    res = subprocess.run(
        ["lake", "env", "lean", "ExportRationals.lean"],
        cwd=HERE,
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    lean_data = json.loads(res.stdout)

    # 1. Cross-check whir-m1-v2 against whir_bits.py and score.json
    claims_path = BENCH_ROOT / "stark/submission/private-spend.open-system.bch-2026.128/whir-m1-v2/claims.json"
    whir_score_path = BENCH_ROOT / "stark/submission/private-spend.open-system.bch-2026.128/whir-m1-v2/score.json"
    with open(claims_path) as f:
        claims = json.load(f)
    with open(whir_score_path) as f:
        whir_score = json.load(f)

    p = claims["openSystem"]["params"]
    a = p["outerAir"]
    air = wb.OuterAirSpec(
        name=a["name"], log_rows=a["logRows"], width=a["width"],
        next_cols=a["nextCols"], num_constraints=a["constraints"],
        max_deg=a["maxDegree"], has_shift=a["hasShift"],
        public_values=a["publicValues"], zk_mask_sumcheck=a["zkMaskSumcheck"],
    )

    def make_w(cons: bool) -> wb.WhirParams:
        return wb.WhirParams(
            name=p["name"], field=p["field"], D=p["extensionDegree"],
            m0=p["whir"]["m0"], log_inv_rate_0=p["whir"]["logInvRate0"],
            fold_factors=tuple(p["whir"]["foldFactors"]),
            domain_shrink=tuple(p["whir"]["domainShrink"]),
            ood_samples=tuple(p["whir"]["oodSamples"]),
            queries=tuple(p["whir"]["queries"]),
            fold_pow=tuple(p["whir"]["powBits"]["fold"]),
            ood_pow=tuple(p["whir"]["powBits"]["ood"]),
            query_pow=tuple(p["whir"]["powBits"]["query"]),
            comb_pow=tuple(p["whir"]["powBits"]["combine"]),
            caps=tuple(p["whir"]["caps"]),
            zk=True,
            row_blinding_var=p["zk"]["rowBlindingVar"],
            zk_blinding_poly=p["zk"]["blindingPoly"],
            folded_selector_lsb=p["zk"]["foldedSelectorLsb"],
            whir_fold_libra_mask=p["zk"]["whirFoldLibraMask"],
            salt_bytes=p["zk"]["saltBytes"],
            digest_bytes=p["digestBytes"],
            multifold_conservative=cons,
        )

    max_diff = 0.0
    print("=== Cross-check 1: whir-m1-v2 (standard Johnson, mus=[8, 5]) ===")
    py_std = wb.evaluate_round_soundness(make_w(False), air, [8, 5], regime="johnson")
    for k, py_bits in sorted(py_std.items()):
        lean_bits = exact_neg_log2(*lean_data["whir_v2_std"][k])
        diff = abs(lean_bits - py_bits)
        max_diff = max(max_diff, diff)
        score_bits = whir_score["calc"]["rounds"][k]["bits"]
        assert diff < 1e-11, f"Mismatch on whir std {k}: lean={lean_bits} py={py_bits}"
        assert round(lean_bits, 2) == score_bits, f"score.json mismatch on {k}: {round(lean_bits, 2)} != {score_bits}"
        print(f"  {k:22s}: Lean={lean_bits:10.6f}  Py={py_bits:10.6f}  score.json={score_bits:6.2f}  |diff|={diff:.2e}")

    print("\n=== Cross-check 2: whir-m1-v2 (conservative multifold, mus=[5, 4]) ===")
    py_cons = wb.evaluate_round_soundness(make_w(True), air, [5, 4], regime="johnson")
    for k, py_bits in sorted(py_cons.items()):
        lean_bits = exact_neg_log2(*lean_data["whir_v2_cons"][k])
        diff = abs(lean_bits - py_bits)
        max_diff = max(max_diff, diff)
        assert diff < 1e-11, f"Mismatch on whir cons {k}: lean={lean_bits} py={py_bits}"
        print(f"  {k:22s}: Lean={lean_bits:10.6f}  Py={py_bits:10.6f}  |diff|={diff:.2e}")

    print("\n=== Cross-check 3: WHIR Union Bounds & whir-m1-v3 PoW-only upgrades ===")
    union_checks = [
        ("whir_v2_std_union16", -math.log2(sum(2.0 ** (-v) for v in py_std.values()))),
        ("whir_v2_cons_union16", -math.log2(sum(2.0 ** (-v) for v in py_cons.values()))),
    ]
    for key, py_val in union_checks:
        lean_bits = exact_neg_log2(*lean_data[key])
        diff = abs(lean_bits - py_val)
        max_diff = max(max_diff, diff)
        assert diff < 1e-11, f"Union mismatch {key}: lean={lean_bits} py={py_val}"
        print(f"  {key:30s}: Lean={lean_bits:10.6f}  Py={py_val:10.6f}  |diff|={diff:.2e}")

    for key in ("whir_v2_std_union_all_steps", "whir_v3a_union16",
                "whir_v3b_std_union_all_steps", "whir_v3b_cons_union16"):
        lean_bits = exact_neg_log2(*lean_data[key])
        print(f"  {key:30s}: Lean={lean_bits:10.6f} bits (exact rational)")

    # 2. Cross-check d28-p2-1tx-cap5 against stark_bits.py and score.json
    vk_path = BENCH_ROOT / "stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5/vk.json"
    d28_score_path = BENCH_ROOT / "stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5/score.json"
    with open(vk_path) as f:
        vk = json.load(f)
    with open(d28_score_path) as f:
        d28_score = json.load(f)

    tables = sb.tables_from_vector(vk)
    s = sb.set_from_vector(vk)
    py_d28 = sb.rounds(tables, s, 6)
    print("\n=== Cross-check 4: d28-p2-1tx-cap5 (m=6, stark_bits.py) ===")
    for k, py_bits in sorted(py_d28.items()):
        lean_bits = exact_neg_log2(*lean_data["d28_p2"][k])
        diff = abs(lean_bits - py_bits)
        max_diff = max(max_diff, diff)
        score_bits = d28_score["calc"]["rounds"][k]["bits"]
        assert diff < 1e-11, f"Mismatch on d28 {k}: lean={lean_bits} py={py_bits}"
        assert round(lean_bits, 2) == score_bits, f"score.json mismatch on d28 {k}: {round(lean_bits, 2)} != {score_bits}"
        print(f"  {k:22s}: Lean={lean_bits:10.6f}  Py={py_bits:10.6f}  score.json={score_bits:6.2f}  |diff|={diff:.2e}")

    py_d28_u5 = -math.log2(sum(2.0 ** (-v) for v in py_d28.values()))
    lean_d28_u5 = exact_neg_log2(*lean_data["d28_p2_union5"])
    diff = abs(lean_d28_u5 - py_d28_u5)
    max_diff = max(max_diff, diff)
    assert diff < 1e-11
    print(f"  {'d28_p2_union5':22s}: Lean={lean_d28_u5:10.6f}  Py={py_d28_u5:10.6f}  |diff|={diff:.2e}")

    # 3. Cross-check D13-d7 (FAST_LB12_Q18 & PROD_LB12_Q17, standard & conservative) against whir_bits.py
    air_d13 = wb.OuterAirSpec(
        name="D13-d7", log_rows=7, width=32, next_cols=12,
        num_constraints=109, max_deg=7, has_shift=True,
        public_values=12, zk_mask_sumcheck=True,
    )

    def make_d13(name: str, q0: int, fp: int, qp: int, cons: bool) -> wb.WhirParams:
        return wb.WhirParams(
            name=name, field="goldilocks", D=3, m0=13, log_inv_rate_0=12,
            fold_factors=(6,), domain_shrink=(), ood_samples=(), queries=(q0,),
            fold_pow=(fp,), ood_pow=(), query_pow=(qp,), comb_pow=(), caps=(0,),
            zk=True, row_blinding_var=True, zk_blinding_poly=False,
            folded_selector_lsb=True, whir_fold_libra_mask=True, salt_bytes=16,
            digest_bytes=32, multifold_conservative=cons,
        )

    d13_cases = [
        ("FAST_LB12_Q18 (std, mu=7)", "d13_fast_q18_std", "d13_fast_q18_std_union11", "d13_fast_q18_std_union_all_steps", make_d13("FAST_LB12_Q18", 18, 25, 25, False), [7], False),
        ("FAST_LB12_Q18 (cons, mu=4)", "d13_fast_q18_cons", "d13_fast_q18_cons_union11", "d13_fast_q18_cons_union_all_steps", make_d13("FAST_LB12_Q18", 18, 25, 25, True), [4], True),
        ("PROD_LB12_Q17 (std, mu=12)", "d13_prod_q17_std", "d13_prod_q17_std_union11", None, make_d13("PROD_LB12_Q17", 17, 27, 28, False), [12], False),
        ("PROD_LB12_Q17 (std uopt, mu=7)", "d13_prod_q17_std_uopt", "d13_prod_q17_std_uopt_union11", "d13_prod_q17_std_uopt_all_steps", make_d13("PROD_LB12_Q17", 17, 27, 28, False), [7], False),
        ("PROD_LB12_Q17 (cons, mu=7)", "d13_prod_q17_cons", "d13_prod_q17_cons_union11", None, make_d13("PROD_LB12_Q17", 17, 27, 28, True), [7], True),
    ]
    d13_max_diff = 0.0
    for title, lean_key, u11_key, uall_key, w_d13, mus, cons in d13_cases:
        print(f"\n=== Cross-check 5: D13-d7 {title} ===")
        py_r = wb.evaluate_round_soundness(w_d13, air_d13, mus, regime="johnson")
        for k, py_bits in sorted(py_r.items()):
            lean_bits = exact_neg_log2(*lean_data[lean_key][k])
            d = abs(lean_bits - py_bits)
            max_diff = max(max_diff, d)
            d13_max_diff = max(d13_max_diff, d)
            assert d < 1e-12, f"Mismatch on D13 {title} {k}: lean={lean_bits} py={py_bits} diff={d}"
            print(f"  {k:22s}: Lean={lean_bits:10.6f}  Py={py_bits:10.6f}  |diff|={d:.2e}")
        py_u11 = -math.log2(sum(2.0 ** (-v) for v in py_r.values()))
        lean_u11 = exact_neg_log2(*lean_data[u11_key])
        d = abs(lean_u11 - py_u11)
        max_diff = max(max_diff, d)
        d13_max_diff = max(d13_max_diff, d)
        assert d < 1e-12, f"Mismatch on D13 {u11_key}: lean={lean_u11} py={py_u11} diff={d}"
        print(f"  {u11_key:32s}: Lean={lean_u11:10.6f}  Py={py_u11:10.6f}  |diff|={d:.2e}")
        if uall_key is not None:
            mults = {"outer_zerocheck_sc": 7, "outer_shift_sc": 7, "r0_fold_pg": 1 if cons else 6, "r0_sumcheck": 6, "final_sumcheck": 7}
            py_uall = -math.log2(sum(mults.get(k, 1) * (2.0 ** (-v)) for k, v in py_r.items()))
            lean_uall = exact_neg_log2(*lean_data[uall_key])
            d = abs(lean_uall - py_uall)
            max_diff = max(max_diff, d)
            d13_max_diff = max(d13_max_diff, d)
            assert d < 1e-12, f"Mismatch on D13 {uall_key}: lean={lean_uall} py={py_uall} diff={d}"
            print(f"  {uall_key:32s}: Lean={lean_uall:10.6f}  Py={py_uall:10.6f}  |diff|={d:.2e}")

    print(f"\nALL CROSS-CHECKS PASSED! Max |Lean - Python| = {max_diff:.2e} bits (D13-d7 max = {d13_max_diff:.2e} < 1e-12).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
