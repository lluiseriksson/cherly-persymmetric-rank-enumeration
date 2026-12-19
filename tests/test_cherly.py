"""Adversarial pytest suite for Cherly (arXiv:1209.6006) all-q resolution."""

from __future__ import annotations

import ast
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

import verify_zero_float as vzf

ROOT = Path(__file__).resolve().parent.parent


def test_ast_zero_float_strict() -> None:
    path = ROOT / "verify_zero_float.py"
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)))
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in {"float", "complex"}


def test_edge_cases_n0_and_i0() -> None:
    for q in (2, 3, 4, 5, 7):
        for k in (1, 2, 5):
            assert vzf.gamma_theorem2(q, 0, k, 0) == 1
            assert vzf.gamma_theorem2(q, 2, k, 0) == 1
            assert vzf.gamma_theorem2(q, 0, k, 1) == 0


def test_total_sum_partition() -> None:
    for q in (2, 3, 4, 5):
        for n in range(0, 4):
            for k in range(1, 6):
                tot = sum(vzf.gamma_theorem2(q, n, k, i) for i in range(min(2 * n, k) + 1))
                assert tot == q ** (n * (k + 1))


def test_cherly_eq14_large_n_and_prime_powers() -> None:
    for q in (2, 3, 4, 5, 8, 9):
        for n in (1, 2, 3, 4, 5):
            if q >= 8 and n >= 4:
                continue
            for k in (2 * n, 2 * n + 1, 2 * n + 3):
                g = vzf.gamma_theorem2(q, n, k, 2 * n)
                prod = q**n
                for j in range(1, n + 1):
                    prod *= q**k - q ** (2 * n - j)
                gl_form = vzf.gl_order(q, n) * (q ** (n * (n + 1))) * vzf.qbin(q, k - n, n)
                assert g == prod == gl_form


def test_corank1_large_n() -> None:
    for q in (2, 3, 4, 5):
        for n in (1, 2, 3, 4):
            for k in (2 * n - 1, 2 * n, 2 * n + 2):
                g = vzf.gamma_theorem2(q, n, k, 2 * n - 1)
                prod = (q ** (n - 1)) * (q**n - 1) * vzf.qint(q, n + 1)
                for j in range(1, n):
                    prod *= q**k - q ** (2 * n - 1 - j)
                assert g == prod


def test_boundary_exception_formula() -> None:
    X, Y = sp.symbols("X Y")
    for q in (2, 3, 4, 5):
        for k in (1, 2, 3):
            P = vzf.P_poly(q, k, X, Y)
            for n in range(k + 1, k + 3):
                true_val = vzf.gamma_theorem2(q, n, k, k)
                poly_val = int(P.subs({X: q**n, Y: q**k}))
                corr = 1
                for j in range(k + 1):
                    corr *= q**n - q**j
                assert true_val - poly_val == corr
                assert corr > 0


def test_exact_individual_u_summand_vanishing() -> None:
    """Every individual u-summand in Theorem 4(a) vanishes at X = q^n for 0 <= n <= k."""
    for q in (2, 3, 5):
        for k in range(1, 6):
            for u in range(1, 4):
                for n in range(0, k + 1):
                    tot = Fraction(0)
                    for t in range(0, k + u + 1):
                        exp = t * (t - 1) // 2 - t * (u - 1) + n * (k + u - t)
                        pow_q = Fraction(q**exp, 1) if exp >= 0 else Fraction(1, q ** (-exp))
                        tot += ((-1) ** t) * pow_q * vzf.qbin(q, k + u + 1, t + 1) * vzf.qbin(q, u + t, t)
                    assert tot == 0


def test_f4_brute_matches_formula() -> None:
    for n in (1, 2):
        for k in (1, 2, 3):
            actual = vzf.brute_rank_distribution(4, n, k)
            expected = [vzf.gamma_theorem2(4, n, k, i) for i in range(min(2 * n, k) + 1)]
            assert actual == expected


def test_summary_json_consistent() -> None:
    summary = json.loads((ROOT / "verify_summary.json").read_text(encoding="utf-8"))
    assert summary["ast_zero_float"] == [0, 0, 0]
    assert summary["cherly_lemma_7_2_exact_match"] is True
    assert summary["cherly_eq_7_2_k9_k10_exact_match"] is True
    assert summary["headlines"]["gamma_8_n4_k8_q2"] == 16 * (256 - 128) * (256 - 64) * (256 - 32) * (256 - 16)
    assert summary["headlines"]["gamma_8_n4_k9_q2"] == 16 * (512 - 128) * (512 - 64) * (512 - 32) * (512 - 16)
