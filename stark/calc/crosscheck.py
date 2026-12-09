#!/usr/bin/env python3
"""Compare stark_bits.py with the research calculator it was packaged from.

  python3 crosscheck.py <research/pq-stark/design-t8> <vk.json>...

For every vk file: rebuild the tables and the set with both code bases and require identical round
figures for every m in 3..24, identical best rows, and (one table) a preprint column equal to
params5.rounds_p3 with regime 'DKT'. Prints one JSON line per file. Exit 1 on any difference.
Run by src/stark/calc.test.ts. Standard library only.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stark_bits as sb  # noqa: E402


def main(argv):
    research, files = argv[0], argv[1:]
    sys.path.insert(0, research)
    cwd = os.getcwd()
    import params8 as p8  # noqa: E402  (imports ../soundness/params5.py and ./bytes8.py)
    import params5 as p5  # noqa: E402
    os.chdir(cwd)
    bad = 0
    for f in files:
        vk = json.load(open(f))
        v = dict(set=vk['params'], shape=vk['shape'], dag=vk['dag'])
        t_old, s_old = p8.tables_from_vector(v), p8.set_from_vector(v)
        t_new, s_new, _ = sb.load_vk(f)
        diffs = []
        if p8.shape_agrees(v, t_old, s_old):
            diffs.append('research shape_agrees reports errors')
        for m in sb.M_RANGE:
            a, b = p8.rounds(t_old, s_old, m), sb.rounds(t_new, s_new, m)
            if a != b:
                diffs.append(f'rounds differ at m={m}')
        old, new = p8.soundness(t_old, s_old), sb.soundness(t_new, s_new)
        if old != new:
            diffs.append('best rows differ')
        dkt = None
        if len(t_new) == 1:
            t, s = t_new[0], s_new
            for m in sb.M_RANGE:
                c = p5.P3(s.name, 'DKT', s.D, t.log_n, s.log_blowup, s.max_log_arity, s.log_final_poly_len, s.Q,
                          query_pow=s.query_pow, commit_pow=s.commit_pow, batch_pow=s.batch_pow, ood_pow=s.ood_pow, m=m,
                          zk=s.zk, rand_cols=s.rc, width=t.width, pre_width=t.pre_width, num_constraints=t.num_constraints,
                          max_deg=t.max_deg, h=s.digest)
                a, b = p5.rounds_p3(c), sb.rounds_preprint(t_new, s_new, m)
                if set(a) != set(b) or any(abs(a[k] - b[k]) > 1e-9 for k in a):
                    diffs.append(f'preprint rounds differ at m={m}')
            dkt = sb.preprint(t_new, s_new)['lambdaIop']
        bad += bool(diffs)
        print(json.dumps(dict(file=os.path.basename(f), set=s_new.name, lambdaIop=new['lam_iop'], lam=new['lam'], strict=new['lam_strict'],
                              binding=new['binding'], m=new['m'], preprint=dkt, differences=diffs), sort_keys=True))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
