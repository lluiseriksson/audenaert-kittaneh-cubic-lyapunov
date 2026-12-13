# Sharp Resolution of Audenaert-Kittaneh Conjecture 8

Companion verification repository for:

> **Sharp Resolution of Audenaert-Kittaneh Conjecture 8 via a Master Cubic-Lyapunov Trace Inequality**
> Lluis Eriksson (Independent Researcher, Östersund, Sweden, `editor@airr.science`), December 2026.

## Main Results

For every integer $n \ge 2$ and every $n$-tuple of positive trace-class operators $A_1, \dots, A_n \in \mathcal{S}_1^+(\mathcal{H})$ on a finite- or infinite-dimensional separable Hilbert space $\mathcal{H}$, with $T := \sum_{j=1}^n \mathrm{Tr}(A_j)$ and $S := \|(A_1 \cdots A_n)\|_1 = \mathrm{Tr}(\sqrt{\sum_{j=1}^n A_j^2})$:

1. **Theorem 1.2 (Master Cubic-Lyapunov Trace Inequality):**
   $$T - S \;\le\; \frac{T^3}{2 S^2} - \frac{1}{2} T \;\le\; \sum_{1 \le j < k \le n} Q(A_j, A_k),$$
   with complete equality characterization (mutually orthogonal constant-eigenvalue strata forming unit-norm tight frames of identical redundancy in the cubic bound, and $A_j A_k = 0$ for all $j \neq k$ in the linear bound across finite and infinite rank).
2. **Theorem 1.3 (Sharp Resolution of Audenaert-Kittaneh Conjecture 8, Eq. 51):**
   $$T - S \;\le\; \sum_{1 \le j < k \le n} \bigl(\mathrm{Tr}(A_j + A_k) - \|A_j - A_k\|_1\bigr),$$
   with globally sharp constant $c = 1$ ($c_{51}(d+1) > 1 - \frac{3}{4d}$ on regular simplices for all $d \ge 2$).
3. **Theorem 1.4 (Binary Block-Lyapunov Contraction Bound and Sharp Resolution of Eq. 52):**
   $$Q(A, B) \;\le\; 4\bigl(\mathrm{Tr}(A + B) - \|(A \; B)\|_1\bigr), \qquad T - S \;\le\; 4 \sum_{1 \le j < k \le n} \bigl(\mathrm{Tr}(A_j + A_k) - \|(A_j \; A_k)\|_1\bigr),$$
   with globally sharp constant $c' = 4$ ($c_{52}(d+1) > 4 - \frac{3}{d}$ for all $d \ge 2$; at $n = 3$, $c_{52}(3) = \frac{2(3-\sqrt{6})}{3(4-\sqrt{6}-\sqrt{2})} \approx 2.6927$, consistent with Audenaert-Kittaneh's empirical estimate "roughly 2.7, for $n = 3$").
4. **Theorem 1.5 (Exact Binary Chain):** $\frac{1}{4} Q(A, B) \le \mathrm{Tr}(A+B) - \mathrm{Tr}\sqrt{A^2+B^2} \le \frac{1}{2}(\mathrm{Tr}(A+B) - \|A-B\|_1)$, both constants sharp, giving $c(2) = 1/2$.
5. **Theorem 1.6 (Exact Classical-Quantum Separation):** For pairwise commuting operators, $c_{\mathrm{comm}} = 1/2$ and $c'_{\mathrm{comm}} = 1$ for all $n \ge 2$, proving exact $2\times$ and $4\times$ non-commutative jumps already broken at $n = 3, d = 2$.

## Three-Layer Machine Verification

- **Layer 1 (`python/verify_zero_float.py`):** Self-auditing zero-float exact rational verifier (`AST = (0, 0, 0)`), emitting deterministic `artifacts/certificates.json`.
- **Layer 2 (`tests/test_conjecture8.py`):** 33 independent tests under `pytest -W error` (complex Hermitian PSD matrices, 60-digit `mpmath`, tight-frame equality saturation, infinite-dimensional truncations, negative sharpness controls).
- **Layer 3 (`lean/AKConjecture8/` + `lean/AuditAxioms.lean`):** Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, `-DwarningAsError=true`, zero `sorry`, zero custom axioms, 85 exported public theorems audited via `#print axioms`).

## Quick Replay

```bash
python python/verify_zero_float.py
git diff --exit-code artifacts/certificates.json
pytest -W error -v tests/test_conjecture8.py
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).

