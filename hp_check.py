#!/usr/bin/env python3
"""High-precision (60-dps mpmath) numerical cross-check of closed-form identities.

NOTE: This script is an independent numerical cross-check ONLY. It does NOT
prove exactness; all exact proofs are analytical (paper/main.tex), verified by
exact rational/integer arithmetic (verify_zero_float.py) and kernel-checked
in Lean 4.36.0 (lean/CherlyPersymmetric.lean).
"""

from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

mp.mp.dps = 60


def qbin_mp(q: int, n: int, k: int) -> mp.mpf:
    if k < 0 or k > n:
        return mp.mpf(0)
    num = mp.mpf(1)
    den = mp.mpf(1)
    qq = mp.mpf(q)
    for j in range(k):
        num *= qq ** (n - j) - 1
        den *= qq ** (j + 1) - 1
    return num / den


def P_poly_mp(q: int, i: int, X_val: mp.mpf, Y_val: mp.mpf) -> mp.mpf:
    if i == 0:
        return mp.mpf(1)
    qq = mp.mpf(q)
    total = mp.mpf(0)
    for r in range(0, i + 1):
        t = i - r
        mob = (mp.mpf(-1) ** t) * (qq ** (t * (t - 1) // 2))
        qby = mp.mpf(1)
        for j in range(t):
            qby *= (Y_val * (qq ** (-r - j)) - 1) / (qq ** (j + 1) - 1)
        inner = mp.mpf(0)
        for s in range(1, r + 2):
            qb2 = mp.mpf(1)
            for j in range(s - 1):
                qb2 *= (Y_val * (qq ** (-r - 1 - j)) - 1) / (qq ** (j + 1) - 1)
            inner += (qq ** (s * (s - 1))) * qbin_mp(q, r + 1, s) * qb2 * (X_val ** (r + 1 - s))
        total += mob * qby * inner
    return total


def main() -> None:
    summary = json.loads(Path(__file__).with_name("verify_summary.json").read_text(encoding="utf-8"))
    hl = summary["headlines"]
    tol = mp.mpf("1e-45")
    checks = 0
    max_rel = mp.mpf(0)

    def check(label: str, lhs: mp.mpf, rhs: mp.mpf) -> None:
        nonlocal checks, max_rel
        denom = max(mp.mpf(1), abs(rhs))
        rel = abs(lhs - rhs) / denom
        if rel > max_rel:
            max_rel = rel
        assert rel < tol, f"mpmath mismatch {label}: rel={rel}"
        checks += 1

    # Full-rank Eq. (1.4) and Corank-1 cross-checks
    for q, n, k, key in [
        (2, 4, 8, "gamma_8_n4_k8_q2"),
        (2, 3, 6, "gamma_6_n3_k6_q2"),
        (4, 2, 4, "gamma_4_n2_k4_q4"),
        (3, 2, 4, "gamma_4_n2_k4_q3"),
    ]:
        val = P_poly_mp(q, 2 * n, mp.mpf(q) ** n, mp.mpf(q) ** k)
        exact = mp.mpf(hl[key])
        check(key, val, exact)
        prod = mp.mpf(q) ** n
        for j in range(1, n + 1):
            prod *= mp.mpf(q) ** k - mp.mpf(q) ** (2 * n - j)
        check(key + "_prod", prod, exact)

    for q, n, k, key in [
        (2, 4, 8, "gamma_7_n4_k8_q2"),
        (2, 3, 6, "gamma_5_n3_k6_q2"),
        (4, 2, 4, "gamma_3_n2_k4_q4"),
        (3, 2, 4, "gamma_3_n2_k4_q3"),
    ]:
        val = P_poly_mp(q, 2 * n - 1, mp.mpf(q) ** n, mp.mpf(q) ** k)
        exact = mp.mpf(hl[key])
        check(key, val, exact)
        qint_np1 = sum(mp.mpf(q) ** j for j in range(n + 1))
        prod = (mp.mpf(q) ** (n - 1)) * (mp.mpf(q) ** n - 1) * qint_np1
        for j in range(1, n):
            prod *= mp.mpf(q) ** k - mp.mpf(q) ** (2 * n - 1 - j)
        check(key + "_prod", prod, exact)

    # Lemma 7.2 evaluations at (n, k) in {(4,9), (5,9), (6,9)}
    for n, key in [(4, "gamma_8_n4_k9_q2"), (5, "gamma_8_n5_k9_q2"), (6, "gamma_8_n6_k9_q2")]:
        check(key, P_poly_mp(2, 8, mp.mpf(2) ** n, mp.mpf(2) ** 9), mp.mpf(hl[key]))

    # Subleading coefficient Eq. (6.2) for i = 2..10 at k = 12
    for i in range(2, 11):
        num = mp.mpf(2) ** (2 * i - 1) - 3 * mp.mpf(2) ** (i - 1) + 1
        den = 3 * mp.mpf(2) ** (i - 3)
        a_i = num / den
        b_i = -(mp.mpf(2) ** (2 * i + 3) - 15 * mp.mpf(2) ** i + 7) / 3
        lhs = a_i * (mp.mpf(2) ** 12) + b_i
        # Compare with 2^{3-i} [i choose 2]_2 * 2^12 + ([i]_2 - 4 [i+1 choose 2]_2)
        qint_i = mp.mpf(2) ** i - 1
        rhs = (mp.mpf(2) ** (3 - i)) * qbin_mp(2, i, 2) * (mp.mpf(2) ** 12) + (qint_i - 4 * qbin_mp(2, i + 1, 2))
        check(f"eq62_i{i}", lhs, rhs)

    # Exact vanishing checks P_i(q^n, q^k) = 0 for 0 <= n <= k < i
    for q in (2, 3):
        for i in (3, 4, 5, 6):
            for k in (1, i - 1):
                for n in range(0, k + 1):
                    check(f"vanish_q{q}_i{i}_n{n}_k{k}", P_poly_mp(q, i, mp.mpf(q) ** n, mp.mpf(q) ** k), mp.mpf(0))

    print(f"MPMATH 60-DPS CROSS-CHECK PASSED: {checks} checks, max_rel={mp.nstr(max_rel, 4)}")


if __name__ == "__main__":
    main()
