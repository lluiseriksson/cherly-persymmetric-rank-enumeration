# cherly-persymmetric-rank-enumeration

Exact rank enumeration of stacked $2 \times k$ Hankel matrices ($2n \times k$ $n$-times persymmetric matrices) over every finite field $\mathbb{F}_q$, resolving all conjectures of Jorgen Cherly (`arXiv:1209.6006`, September 2012) and identifying the exact boundary correction at $k = i < n$.

Author: Lluis Eriksson (MIT License).

## Main Results

1. **Theorem 2 (Subspace shift-expansion count):** For every finite field $\mathbb{F}_q$ and all integers $k \ge 1$, $1 \le d \le k$, $1 \le s \le \min(d, k - d + 1)$, the number of $d$-dimensional $\mathbb{F}_q$-subspaces $L \subseteq \mathbb{F}_q[T]_{<k}$ with $\dim(L + TL) = d + s$ is $c_q(k, d, s) = q^{s(s-1)} \binom{k-d+1}{s}_q \binom{d-1}{s-1}_q$.
2. **Theorem 3 (Exact rank distribution and canonical bivariate polynomial):** Mobius inversion on the subspace lattice $\mathcal{L}(\mathbb{F}_q[T]_{<k})$ gives an exact closed form $\Gamma_i(n, k; q)$ for all $n \ge 0$, $k \ge 1$, $0 \le i \le k$ and a canonical polynomial $P_i(X, Y) \in \mathbb{Q}(q)[X, Y]$ satisfying $\Gamma_i(n, k; q) = P_i(q^n, q^k)$ for all $k > i$ and $\Gamma_i(n, i; q) = P_i(q^n, q^i) + \prod_{j=0}^i (q^n - q^j)$ at $k = i$.
3. **Lemma 4 (Walk-core bounds):** Viewing $M$ as a $2 \times k$ block-Hankel matrix yields $\deg_Y P_i(X, Y) \le \lfloor i/2 \rfloor$ and exact leading coefficients $q^n$ for $i = 2n$ and $q^{n-1}(q^n - 1)[n+1]_q$ for $i = 2n - 1$.
4. **Theorem 5 (Exact vanishing, Cherly Eq. (1.4), and corank-1 product):** $P_i(q^n, q^k) = 0$ for all $0 \le n \le k \le i - 1$. This implies $\Gamma_{2n}(n, k; q) = q^n \prod_{j=1}^n (q^k - q^{2n-j})$ for all $k \ge 2n$ (Cherly Eq. (1.4) for all $q$) and $\Gamma_{2n-1}(n, k; q) = q^{n-1}(q^n - 1)[n+1]_q \prod_{j=1}^{n-1} (q^k - q^{2n-1-j})$ for all $k \ge 2n - 1$.
5. **Theorem 6 (Cherly Eqs. (1.2), (1.3), (1.5), (1.6), Lemma 6.1, Lemma 7.2):** Complete resolution for all $q$, exact subleading coefficient $a_{i-1}^{(i)}(Y; q)$, analytical triangular-grid certificate matching Lemma 7.2, and sharp boundary exception $\Gamma_k(n, k; q) - P_k(q^n, q^k) = \prod_{j=0}^k (q^n - q^j) > 0$ at $k = i < n$.

## Verification Layers

- `verify_zero_float.py`: exact integer/rational verification (AST zero-float `(0,0,0)`), outputting `verify_summary.json`.
- `hp_check.py`: 60-digit `mpmath` numerical cross-check only (does not prove exactness).
- `tests/test_cherly.py`: 9 adversarial `pytest -W error` tests.
- `lean/CherlyPersymmetric.lean` and `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization of 31 audited declarations (22 universal algebraic identities + 9 finite certificates; `-DwarningAsError=true`, `lake env leanchecker --fresh CherlyPersymmetric`, axioms subset of `{propext, Quot.sound}`).
- `check_tex_parity.py`: verifies parity between LaTeX table cells in `paper/main.tex`, `verify_summary.json`, and the 31 audited Lean declaration names.
- `paper/main.tex` and `paper/main.pdf`: self-contained manuscript.
- `SHA256SUMS`: LF-normalized integrity manifest checked in CI.
