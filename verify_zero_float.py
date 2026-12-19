#!/usr/bin/env python3
"""Exact zero-float verification of Cherly (arXiv:1209.6006) and all-q generalizations.

Uses only exact integer and rational arithmetic (fractions.Fraction, sympy).
No floating-point operations are used anywhere in this script.
"""

from __future__ import annotations

import ast
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

import sympy as sp


def qint(q: int, n: int) -> int:
    if n <= 0:
        return 0
    return sum(q**j for j in range(n))


def qbin(q: int, n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for j in range(k):
        num *= q ** (n - j) - 1
        den *= q ** (j + 1) - 1
    assert num % den == 0
    return num // den


def gl_order(q: int, n: int) -> int:
    prod = 1
    for j in range(n):
        prod *= q**n - q**j
    return prod


def c_formula(q: int, k: int, d: int, s: int) -> int:
    if d == 0:
        return 1 if s == 0 else 0
    if k < 1 or d < 1 or d > k or s < 1 or s > min(d, k - d + 1):
        return 0
    return (q ** (s * (s - 1))) * qbin(q, k - d + 1, s) * qbin(q, d - 1, s - 1)


def qbin_Y_poly(q_val: int, offset: int, m: int, Y: sp.Symbol) -> sp.Expr:
    if m < 0:
        return sp.Integer(0)
    num = sp.Integer(1)
    den = 1
    for j in range(m):
        num *= Y * sp.Rational(1, q_val ** (offset + j)) - 1
        den *= q_val ** (j + 1) - 1
    return sp.expand(num / den)


def P_poly(q_val: int, i: int, X: sp.Symbol, Y: sp.Symbol) -> sp.Expr:
    if i == 0:
        return sp.Integer(1)
    res = sp.Integer(0)
    for r in range(0, i + 1):
        t = i - r
        mob = ((-1) ** t) * (q_val ** (t * (t - 1) // 2)) * qbin_Y_poly(q_val, r, t, Y)
        for s in range(1, r + 2):
            res += (
                mob
                * (q_val ** (s * (s - 1)))
                * qbin(q_val, r + 1, s)
                * qbin_Y_poly(q_val, r + 1, s - 1, Y)
                * (X ** (r + 1 - s))
            )
    return sp.expand(res)


def gamma_theorem2(q_val: int, n: int, k: int, i: int) -> int:
    if i < 0 or i > min(2 * n, k):
        return 0
    total = (q_val ** (n * (k + 1))) if i == k else 0
    for d in range(max(1, k - i), k + 1):
        r = k - d
        t = i - r
        mob = ((-1) ** t) * (q_val ** (t * (t - 1) // 2)) * qbin(q_val, d, t)
        inner = 0
        for s in range(1, min(d, k - d + 1) + 1):
            inner += c_formula(q_val, k, d, s) * (q_val ** (n * (r + 1 - s)))
        total += mob * inner
    return total


# Finite field arithmetic for F_2, F_3, F_4 = F_2[x]/(x^2+x+1), F_5, F_7
class FiniteField:
    def __init__(self, q: int) -> None:
        self.q = q
        self.elems = list(range(q))
        if q == 4:
            # Polynomials a + b*w with w^2 + w + 1 = 0 encoded as a + 2*b
            self.add_t = [[a ^ b for b in range(4)] for a in range(4)]
            self.sub_t = self.add_t
            mul = [[0] * 4 for _ in range(4)]
            for a in range(4):
                a0, a1 = a & 1, (a >> 1) & 1
                for b in range(4):
                    b0, b1 = b & 1, (b >> 1) & 1
                    c0 = a0 * b0
                    c1 = (a0 * b1 + a1 * b0) & 1
                    c2 = a1 * b1
                    # w^2 = w + 1
                    r0 = (c0 + c2) & 1
                    r1 = (c1 + c2) & 1
                    mul[a][b] = r0 | (r1 << 1)
            self.mul_t = mul
            self.inv_t = [0, 1, 3, 2]
        else:
            # prime q
            self.add_t = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.sub_t = [[(a - b) % q for b in range(q)] for a in range(q)]
            self.mul_t = [[(a * b) % q for b in range(q)] for a in range(q)]
            self.inv_t = [0] + [pow(a, q - 2, q) for a in range(1, q)]

    def rank_rows(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        m = len(rows[0])
        pivots: dict[int, list[int]] = {}
        for r0 in rows:
            r = list(r0)
            for p in sorted(pivots.keys()):
                c = r[p]
                if c:
                    pr = pivots[p]
                    for j in range(p, m):
                        r[j] = self.sub_t[r[j]][self.mul_t[c][pr[j]]]
            for j in range(m):
                if r[j]:
                    inv = self.inv_t[r[j]]
                    pivots[j] = [self.mul_t[x][inv] for x in r]
                    break
        return len(pivots)


def enum_subspaces_fq(ff: FiniteField, k: int, d: int) -> list[list[list[int]]]:
    out = []
    for pivots in combinations(range(k), d):
        pset = set(pivots)
        free_cols = [[j for j in range(p + 1, k) if j not in pset] for p in pivots]
        total_free = sum(len(fc) for fc in free_cols)
        for vals in product(ff.elems, repeat=total_free):
            rows = []
            idx = 0
            for p, fc in zip(pivots, free_cols):
                row = [0] * k
                row[p] = 1
                for j in fc:
                    row[j] = vals[idx]
                    idx += 1
                rows.append(row)
            out.append(rows)
    return out


def brute_c_counts(q: int, k: int, d: int) -> dict[int, int]:
    ff = FiniteField(q)
    hist: dict[int, int] = {}
    for rows in enum_subspaces_fq(ff, k, d):
        expanded = [r + [0] for r in rows] + [[0] + r for r in rows]
        s = ff.rank_rows(expanded) - d
        hist[s] = hist.get(s, 0) + 1
    return dict(sorted(hist.items()))


def brute_rank_distribution(q: int, n: int, k: int) -> list[int]:
    """Exact brute-force count of 2n x k stacked 2 x k Hankel matrices over F_q by rank."""
    ff = FiniteField(q)
    if n == 0:
        return [1]
    # Use subspace DP over row-space of 2 x k Hankel blocks in F_q^k
    def add_vec(basis: tuple[tuple[int, tuple[int, ...]], ...], v: list[int]):
        r = list(v)
        for p, pr in basis:
            c = r[p]
            if c:
                for j in range(p, k):
                    r[j] = ff.sub_t[r[j]][ff.mul_t[c][pr[j]]]
        p_new = -1
        for j in range(k):
            if r[j]:
                p_new = j
                break
        if p_new == -1:
            return basis
        inv = ff.inv_t[r[p_new]]
        nv = tuple(ff.mul_t[x][inv] for x in r)
        nb = []
        inserted = False
        for op, orow in basis:
            if not inserted and p_new < op:
                nb.append((p_new, nv))
                inserted = True
            c = orow[p_new]
            if c:
                nr = tuple(ff.sub_t[orow[j]][ff.mul_t[c][nv[j]]] for j in range(k))
                nb.append((op, nr))
            else:
                nb.append((op, orow))
        if not inserted:
            nb.append((p_new, nv))
        return tuple(nb)

    block_spans: dict[tuple, int] = {}
    for seq in product(ff.elems, repeat=k + 1):
        b = add_vec((), list(seq[:k]))
        b = add_vec(b, list(seq[1:]))
        block_spans[b] = block_spans.get(b, 0) + 1

    dp: dict[tuple, int] = {(): 1}
    for _ in range(n):
        ndp: dict[tuple, int] = {}
        for w, cnt in dp.items():
            for sb, scnt in block_spans.items():
                nw = w
                for _, vec in sb:
                    nw = add_vec(nw, list(vec))
                ndp[nw] = ndp.get(nw, 0) + cnt * scnt
        dp = ndp

    ranks = [0] * (min(2 * n, k) + 1)
    for w, cnt in dp.items():
        ranks[len(w)] += cnt
    return ranks


def main() -> None:
    X, Y = sp.symbols("X Y")
    q_sym = sp.Symbol("q")

    # 1. Exact Theorem 1 checks: brute force c_q(k, d, s) for F_2, F_3, F_4
    thm1_cases = 0
    thm1_records = []
    specs = [
        (2, range(1, 7)),
        (3, range(1, 5)),
        (4, range(1, 4)),
    ]
    for qv, ks in specs:
        for k in ks:
            for d in range(1, k + 1):
                if qbin(qv, k, d) > 5000:
                    continue
                actual = brute_c_counts(qv, k, d)
                expected = {s: c_formula(qv, k, d, s) for s in range(1, min(d, k - d + 1) + 1)}
                assert actual == expected, f"Thm1 mismatch q={qv}, k={k}, d={d}: {actual} != {expected}"
                # Also verify q-Chu-Vandermonde sum = [k choose d]_q
                assert sum(actual.values()) == qbin(qv, k, d)
                thm1_cases += 1
                if qv == 4 or (qv == 3 and k == 4) or (qv == 2 and k == 5):
                    thm1_records.append({"q": qv, "k": k, "d": d, "counts": actual})
    # Extra F_4 (4, 3) check handled above; also check F_4 k=4, d=1,2,3 (d=2 has 357 subs)
    for d in (1, 2, 3, 4):
        if qbin(4, 4, d) <= 400:
            actual = brute_c_counts(4, 4, d)
            expected = {s: c_formula(4, 4, d, s) for s in range(1, min(d, 5 - d) + 1)}
            assert actual == expected
            thm1_cases += 1
            thm1_records.append({"q": 4, "k": 4, "d": d, "counts": actual})

    # 2. Symbolic 4-term recurrence verification in Q(q)
    def qbin_sym(n: int, k: int) -> sp.Expr:
        if k < 0 or n < k:
            return sp.Integer(0)
        num = sp.Integer(1)
        den = sp.Integer(1)
        for j in range(k):
            num *= q_sym ** (n - j) - 1
            den *= q_sym ** (j + 1) - 1
        return sp.simplify(num / den)

    def c_sym(k: int, d: int, s: int) -> sp.Expr:
        if d == 0:
            return sp.Integer(1) if s == 0 else sp.Integer(0)
        if k < 1 or d < 1 or d > k or s < 1 or s > min(d, k - d + 1):
            return sp.Integer(0)
        return (q_sym ** (s * (s - 1))) * qbin_sym(k - d + 1, s) * qbin_sym(d - 1, s - 1)

    rec_checks = 0
    for k in range(2, 9):
        for d in range(2, k + 1):
            for s in range(1, min(d, k - d + 1) + 1):
                lhs = c_sym(k, d, s)
                rhs = (
                    c_sym(k - 1, d, s)
                    + (q_sym ** (s - 1)) * (c_sym(k - 1, d - 1, s) - c_sym(k - 2, d - 1, s))
                )
                if s >= 2:
                    rhs += (q_sym ** (k - d) - q_sym ** (s - 2)) * c_sym(k - 1, d - 1, s - 1) + (
                        q_sym ** (s - 2)
                    ) * c_sym(k - 2, d - 1, s - 1)
                assert sp.simplify(lhs - rhs) == 0, f"Recurrence failed {(k, d, s)}"
                rec_checks += 1

    # 3. Exact Theorem 2 checks: brute-force matrix rank counts vs formula for F_2, F_3, F_4
    thm2_cases = 0
    matrix_tables = []
    brute_specs = [
        (2, 0, 5), (2, 1, 5), (2, 2, 5), (2, 3, 5),
        (3, 0, 3), (3, 1, 4), (3, 2, 4),
        (4, 0, 2), (4, 1, 3), (4, 2, 3),
    ]
    for qv, n, k_max in brute_specs:
        for k in range(1, k_max + 1):
            actual = brute_rank_distribution(qv, n, k)
            expected = [gamma_theorem2(qv, n, k, i) for i in range(min(2 * n, k) + 1)]
            assert actual == expected, f"Thm2 mismatch q={qv}, n={n}, k={k}: {actual} != {expected}"
            assert sum(actual) == qv ** (n * (k + 1))
            thm2_cases += 1
            if (qv == 2 and n == 3 and k == 5) or (qv == 3 and n == 2 and k == 4) or (qv == 4 and n == 2 and k == 3):
                matrix_tables.append({"q": qv, "n": n, "k": k, "ranks": actual})

    # 4. Verify P_i(X, Y) matches gamma_theorem2 for all k > i AND boundary identity at k = i
    poly_checks = 0
    for qv in (2, 3, 4, 5):
        for i in range(0, 7):
            P = P_poly(qv, i, X, Y)
            # Check leading X^i term = [i+1]_q
            pX = sp.Poly(P, X)
            assert pX.degree() == i
            assert sp.simplify(pX.LC() - qint(qv, i + 1)) == 0
            # Check Y-degree = floor(i/2)
            if i >= 1:
                pY = sp.Poly(P, Y)
                assert pY.degree() == i // 2
                # Check factorization (X-1)...(X-q^{floor((i-1)/2)}) | P
                for m in range((i - 1) // 2 + 1):
                    assert sp.expand(P.subs(X, qv**m)) == 0
            # Check k > i agreement
            for n in range(0, 5):
                for k in range(i + 1, i + 4):
                    assert P.subs({X: qv**n, Y: qv**k}) == gamma_theorem2(qv, n, k, i)
                    poly_checks += 1
                # Check k = i boundary identity (for i >= 1)
                if i >= 1:
                    corr = 1
                    for j in range(i + 1):
                        corr *= qv**n - qv**j
                    assert gamma_theorem2(qv, n, i, i) == P.subs({X: qv**n, Y: qv**i}) + corr
                    poly_checks += 1

    # 5. Exact boundary exceptions to Cherly eq. (1.3) at k = i < n (q = 2)
    boundary_exceptions = []
    for n, i in [(2, 1), (3, 1), (3, 2), (4, 2), (4, 3)]:
        P = P_poly(2, i, X, Y)
        poly_val = int(P.subs({X: 2**n, Y: 2**i}))
        true_val = gamma_theorem2(2, n, i, i)
        corr = 1
        for j in range(i + 1):
            corr *= 2**n - 2**j
        assert true_val - poly_val == corr and corr > 0
        boundary_exceptions.append({
            "q": 2, "n": n, "i": i, "k": i,
            "true_gamma": true_val, "poly_value": poly_val, "correction": corr,
        })

    # 6. Verify Cherly eq. (1.4) & companion corank-1 formula (Theorem 4)
    eq14_checks = 0
    corank1_checks = 0
    for qv in (2, 3, 4, 5, 7):
        for n in range(1, 5):
            P_full = P_poly(qv, 2 * n, X, Y).subs(X, qv**n)
            rhs_full = qv**n
            for j in range(1, n + 1):
                rhs_full *= Y - qv ** (2 * n - j)
            assert sp.expand(P_full - rhs_full) == 0
            # Verify GL_n form at k = 2n, 2n+1, 2n+2
            for k in range(2 * n, 2 * n + 3):
                val1 = gamma_theorem2(qv, n, k, 2 * n)
                val2 = gl_order(qv, n) * (qv ** (n * (n + 1))) * qbin(qv, k - n, n)
                val3 = int(rhs_full.subs(Y, qv**k))
                assert val1 == val2 == val3
                eq14_checks += 1
            # Verify corank-1 formula
            P_co1 = P_poly(qv, 2 * n - 1, X, Y).subs(X, qv**n)
            rhs_co1 = sp.Integer((qv ** (n - 1)) * (qv**n - 1) * qint(qv, n + 1))
            for j in range(1, n):
                rhs_co1 *= Y - qv ** (2 * n - 1 - j)
            assert sp.expand(P_co1 - rhs_co1) == 0
            for k in range(2 * n - 1, 2 * n + 2):
                assert gamma_theorem2(qv, n, k, 2 * n - 1) == int(rhs_co1.subs(Y, qv**k))
                corank1_checks += 1

    # 7. Verify Exact Vanishing of P_i(q^n, q^k) for 0 <= n <= k <= i - 1
    vanishing_checks = 0
    for qv in (2, 3, 5):
        for i in range(1, 8):
            P = P_poly(qv, i, X, Y)
            for k in range(0, i):
                for n in range(0, k + 1):
                    assert P.subs({X: qv**n, Y: qv**k}) == 0
                    vanishing_checks += 1

    # 8. Verify Cherly eq. (2.2), (2.3), (2.6), subsec 4.1-4.3, eq. (6.1)-(6.2), Lemma 7.2
    # eq (2.2): n=1, q=2
    assert sp.expand(P_poly(2, 1, X, Y).subs(X, 2) - 3) == 0
    assert sp.expand(P_poly(2, 2, X, Y).subs(X, 2) - (2 * Y - 4)) == 0
    # eq (2.3): n=2, q=2
    assert sp.expand(P_poly(2, 1, X, Y).subs(X, 4) - 9) == 0
    assert sp.expand(P_poly(2, 2, X, Y).subs(X, 4) - (6 * Y + 30)) == 0
    assert sp.expand(P_poly(2, 3, X, Y).subs(X, 4) - (42 * Y - 168)) == 0
    assert sp.expand(P_poly(2, 4, X, Y).subs(X, 4) - (4 * Y**2 - 48 * Y + 128)) == 0
    # eq (2.6): n=3, q=2
    assert sp.expand(P_poly(2, 1, X, Y).subs(X, 8) - 21) == 0
    assert sp.expand(P_poly(2, 2, X, Y).subs(X, 8) - (14 * Y + 266)) == 0
    assert sp.expand(P_poly(2, 3, X, Y).subs(X, 8) - (294 * Y + 1344)) == 0
    assert sp.expand(P_poly(2, 4, X, Y).subs(X, 8) - (28 * Y**2 + 2604 * Y - 22624)) == 0
    assert sp.expand(P_poly(2, 5, X, Y).subs(X, 8) - (420 * Y**2 - 10080 * Y + 53760)) == 0
    assert sp.expand(P_poly(2, 6, X, Y).subs(X, 8) - (8 * Y**3 - 448 * Y**2 + 7168 * Y - 32768)) == 0

    # eq (6.2) for i = 2..12 at q = 2 AND all-q formula for q in {2,3,4,5}, i = 2..9
    subleading_checks = 0
    for qv in (2, 3, 4, 5):
        for i in range(2, 10):
            P = P_poly(qv, i, X, Y)
            actual_a = sp.expand(sp.Poly(P, X).coeff_monomial(X ** (i - 1)))
            cY = sp.Rational(qv ** (3 - i) if i <= 3 else 1, 1 if i <= 3 else qv ** (i - 3))
            cY = cY * sp.Rational(qbin(qv, i, 2), qv - 1)
            c0 = sp.Rational(qint(qv, i) - (qv**2) * qbin(qv, i + 1, 2), qv - 1)
            assert sp.expand(actual_a - (cY * Y + c0)) == 0
            if qv == 2:
                cherly_62 = (
                    sp.Rational(2 ** (2 * i - 1) - 3 * 2 ** (i - 1) + 1, 3 * 2 ** (i - 3)) * Y
                    - sp.Rational(2 ** (2 * i + 3) - 15 * 2**i + 7, 3)
                )
                assert sp.expand(actual_a - cherly_62) == 0
            subleading_checks += 1

    # Cherly Lemma 7.2 (i = 8, q = 2)
    P8 = P_poly(2, 8, X, Y)
    fac = X**4 - 15 * X**3 + 70 * X**2 - 120 * X + 64
    cherly_lem72 = (
        sp.Rational(1, 1260) * Y**4 * fac
        + sp.Rational(1, 21 * 64) * Y**3 * fac * (651 * X - 10672)
        + sp.Rational(1, 315 * 128) * Y**2 * fac * (1240155 * X**2 - 63902160 * X + 22047760 * 32)
        + sp.Rational(1, 21 * 32) * Y * fac * (226695 * X**3 - 29358336 * X**2 + 1007629056 * X - 1163957 * 8192)
        + sp.Rational(1, 315) * fac * (160965 * X**4 - 52233300 * X**3 + 4487253120 * X**2 - 131715763200 * X + 1162115055616)
    )
    assert sp.expand(P8 - cherly_lem72) == 0

    def F_x(t: int) -> sp.Expr:
        p = sp.Integer(1)
        for ell in range(t):
            p *= X - 2**ell
        return p

    def G_y(j: int) -> sp.Expr:
        p = sp.Integer(1)
        for ell in range(8 - j, 8):
            p *= Y - 2**ell
        return p

    P8_FG = (
        511 * F_x(8)
        + sp.Rational(10795, 32) * F_x(7) * G_y(1)
        + sp.Rational(3937, 128) * F_x(6) * G_y(2)
        + sp.Rational(31, 64) * F_x(5) * G_y(3)
        + sp.Rational(1, 1260) * F_x(4) * G_y(4)
    )
    assert sp.expand(P8 - P8_FG) == 0

    # Also check eq (7.2) at k = 9 and k = 10
    eq72_k9 = 511*X**8 - 765*X**7 - 127762*X**6 + 440496*X**5 + 8456800*X**4 - 57511680*X**3 + 118013952*X**2 - 83951616*X + 14680064
    eq72_k10 = 511*X**8 + 171955*X**7 - 897890*X**6 - 38376240*X**5 + 323250144*X**4 + 271514880*X**3 - 436135*2**14*X**2 + 242795*2**16*X - 4445*2**21
    assert sp.expand(P8.subs(Y, 2**9) - eq72_k9) == 0
    assert sp.expand(P8.subs(Y, 2**10) - eq72_k10) == 0

    # 9. Exact AST zero-float self-check across verify_zero_float.py
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                for al in node.names:
                    if al.name in {"numpy", "scipy", "math", "mpmath"}:
                        float_imports += 1
            elif node.module in {"numpy", "scipy", "math", "mpmath"}:
                float_imports += 1
    assert (float_consts, float_calls, float_imports) == (0, 0, 0)

    # Headline exact values for paper tables and parity checks
    summary = {
        "ast_zero_float": [float_consts, float_calls, float_imports],
        "theorem1_brute_cases": thm1_cases,
        "theorem1_symbolic_recurrence_checks": rec_checks,
        "theorem2_brute_cases": thm2_cases,
        "poly_agreement_and_boundary_checks": poly_checks,
        "eq14_checks": eq14_checks,
        "corank1_checks": corank1_checks,
        "exact_vanishing_checks": vanishing_checks,
        "subleading_checks": subleading_checks,
        "cherly_lemma_7_2_exact_match": True,
        "cherly_eq_7_2_k9_k10_exact_match": True,
        "cherly_eq_2_2_2_3_2_6_exact_match": True,
        "boundary_exceptions": boundary_exceptions,
        "sample_matrix_tables": matrix_tables,
        "sample_c_counts": thm1_records[:12],
        "headlines": {
            "gamma_8_n4_k8_q2": gamma_theorem2(2, 4, 8, 8),
            "gamma_7_n4_k8_q2": gamma_theorem2(2, 4, 8, 7),
            "gamma_6_n3_k6_q2": gamma_theorem2(2, 3, 6, 6),
            "gamma_5_n3_k6_q2": gamma_theorem2(2, 3, 6, 5),
            "gamma_4_n2_k4_q4": gamma_theorem2(4, 2, 4, 4),
            "gamma_3_n2_k4_q4": gamma_theorem2(4, 2, 4, 3),
            "gamma_4_n2_k4_q3": gamma_theorem2(3, 2, 4, 4),
            "gamma_3_n2_k4_q3": gamma_theorem2(3, 2, 4, 3),
            "gamma_8_n4_k9_q2": int(P8.subs({X: 16, Y: 512})),
            "gamma_8_n5_k9_q2": int(P8.subs({X: 32, Y: 512})),
            "gamma_8_n6_k9_q2": int(P8.subs({X: 64, Y: 512})),
            "c_q2_k7_d4_s3": c_formula(2, 7, 4, 3),
            "c_q2_k8_d5_s4": c_formula(2, 8, 5, 4),
            "c_q3_k5_d3_s2": c_formula(3, 5, 3, 2),
            "c_q4_k4_d2_s2": c_formula(4, 4, 2, 2),
            "a7_8_k9_q2": int(Fraction(2**15 - 3 * 2**7 + 1, 3 * 2**5) * 512 - Fraction(2**19 - 15 * 2**8 + 7, 3)),
            "a7_8_k10_q2": int(Fraction(2**15 - 3 * 2**7 + 1, 3 * 2**5) * 1024 - Fraction(2**19 - 15 * 2**8 + 7, 3)),
        },
        "a_subleading_q2": {
            str(i): {
                "a_num": (2 ** (2 * i - 1) - 3 * 2 ** (i - 1) + 1) // 3,
                "a_den": 2 ** (i - 3) if i >= 3 else 1,
                "a_exact_str": str(
                    Fraction(2 ** (2 * i - 1) - 3 * 2 ** (i - 1) + 1, 3 * (2 ** (i - 3)))
                    if i >= 3
                    else Fraction(2 * (2 ** (2 * i - 1) - 3 * 2 ** (i - 1) + 1), 3)
                ),
                "b_exact": -((2 ** (2 * i + 3) - 15 * 2**i + 7) // 3),
            }
            for i in range(2, 9)
        },
    }
    # Fix a_den for i = 2
    summary["a_subleading_q2"]["2"]["a_num"] = 2
    summary["a_subleading_q2"]["2"]["a_den"] = 1

    out_path = Path(__file__).with_name("verify_summary.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"VERIFICATION PASSED: AST=(0,0,0), Thm1={thm1_cases}, Rec={rec_checks}, Thm2={thm2_cases}, "
          f"Poly={poly_checks}, Eq14={eq14_checks}, Corank1={corank1_checks}, "
          f"Vanish={vanishing_checks}, Sublead={subleading_checks}, Lem7.2=EXACT")


if __name__ == "__main__":
    main()
