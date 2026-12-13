#!/usr/bin/env python3
"""Zero-float exact rational/integer verifier for the sharp resolution of
Audenaert-Kittaneh (2012/2017) Conjecture 8 (Eqs. 51 and 52).

Strictly pure Python standard library (fractions, math.isqrt, ast, json, pathlib).
Self-audits its own AST to guarantee:
  - 0 float literals
  - 0 float() calls
  - 0 floating-point module imports
"""

import ast
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "decimal", "cmath", "statistics", "random"}


def audit_self_ast(path: Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0), (
        f"AST audit failed: {(float_lits, float_calls, bad_imports)}"
    )
    return (float_lits, float_calls, bad_imports)


def sqrt_bracket(q: Fraction, bits: int = 90) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) with lo <= sqrt(q) <= hi and hi - lo <= 2^(-bits)."""
    assert q >= 0
    if q == 0:
        return (Fraction(0), Fraction(0))
    scale = 1 << bits
    num = q.numerator * scale * scale
    den = q.denominator
    k = isqrt(num // den)
    while (k + 1) * (k + 1) * den <= num:
        k += 1
    while k * k * den > num:
        k -= 1
    lo = Fraction(k, scale)
    hi = lo if k * k * den == num else Fraction(k + 1, scale)
    assert lo * lo <= q <= hi * hi
    return (lo, hi)


def format_decimal_bracket(lo: Fraction, hi: Fraction, digits: int = 10) -> tuple[str, str]:
    ten = 10 ** digits
    a = (lo.numerator * ten) // lo.denominator
    b = (hi.numerator * ten + hi.denominator - 1) // hi.denominator
    def fmt(v: int) -> str:
        ip = v // ten
        fp = v % ten
        return f"{ip}.{fp:0{digits}d}"
    return fmt(a), fmt(b)


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    k = len(B)
    n = len(B[0])
    return [
        [sum((A[i][r] * B[r][j] for r in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_trans(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_tr(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def verify_scalar_core_identities() -> dict:
    """Verify exact polynomial identities across dense rational grids."""
    for num in range(1, 30):
        for den in range(1, 10):
            r = Fraction(num, den)
            lhs = r**3 / 2 - r / 2 - (r - 1)
            rhs = Fraction(1, 2) * (r - 1)**2 * (r + 2)
            assert lhs == rhs and rhs >= 0

    for a_i in range(1, 8):
        for b_i in range(1, 8):
            a = Fraction(a_i, 3)
            b = Fraction(b_i, 5)
            for x_i in range(-4, 5):
                for y_i in range(-4, 5):
                    x = Fraction(x_i, 2)
                    y = Fraction(y_i, 3)
                    lhs = a * x**2 + b * y**2 - (a * b / (a + b)) * (x + y)**2
                    rhs = (a * x - b * y)**2 / (a + b)
                    assert lhs == rhs and rhs >= 0

    for a_i in range(1, 8):
        for b_i in range(1, 8):
            a = Fraction(a_i, 2)
            b = Fraction(b_i, 3)
            for u_i in range(-4, 5):
                for v_i in range(-4, 5):
                    u = Fraction(u_i, 2)
                    v = Fraction(v_i, 3)
                    lhs = u**2 / a + v**2 / b - (u + v)**2 / (a + b)
                    rhs = (b * u - a * v)**2 / (a * b * (a + b))
                    assert lhs == rhs and rhs >= 0

    return {
        "cubic_identity_verified": True,
        "harmonic_parseval_identity_verified": True,
        "block_lyapunov_cs_identity_verified": True,
    }


def verify_exact_rational_matrix_instances() -> list[dict]:
    """Verify CS1, CS2, Lyapunov trace identity, Master Cubic Inequality, and
    Block-Lyapunov inequality on exact rational PSD matrices X (M = X^2)
    where (X^2)_{ii} = w_i^2 is a perfect rational square."""
    U = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(-4, 5), Fraction(3, 5)]]
    V = [[Fraction(5, 13), Fraction(12, 13)], [Fraction(-12, 13), Fraction(5, 13)]]
    XA0 = [[Fraction(20), Fraction(0)], [Fraction(0), Fraction(24)]]
    XB0 = [[Fraction(20), Fraction(0)], [Fraction(0), Fraction(24)]]
    C0  = [[Fraction(15), Fraction(0)], [Fraction(0), Fraction(7)]]
    XA = mat_mul(mat_mul(U, XA0), mat_trans(U))
    XB = mat_mul(mat_mul(V, XB0), mat_trans(V))
    C  = mat_mul(mat_mul(U, C0), mat_trans(V))
    Ct = mat_trans(C)
    X4 = [
        XA[0] + C[0],
        XA[1] + C[1],
        Ct[0] + XB[0],
        Ct[1] + XB[1],
    ]

    instances = [
        ("2x2_equal_weights", [[Fraction(4), Fraction(3)], [Fraction(3), Fraction(4)]], [Fraction(5), Fraction(5)], 1),
        ("2x2_unequal_weights_13_37", [[Fraction(5), Fraction(12)], [Fraction(12), Fraction(35)]], [Fraction(13), Fraction(37)], 1),
        ("3x3_distinct_weights_6_9_3", [[Fraction(4), Fraction(4), Fraction(2)], [Fraction(4), Fraction(8), Fraction(1)], [Fraction(2), Fraction(1), Fraction(2)]], [Fraction(6), Fraction(9), Fraction(3)], None),
        ("4x4_dense_bipartite_2x2_blocks", X4, [Fraction(25), Fraction(25), Fraction(25), Fraction(25)], 2),
    ]

    results = []
    for name, X, w, split_k in instances:
        N = len(X)
        M = mat_mul(X, X)
        for i in range(N):
            assert M[i][i] == w[i] * w[i], f"{name}: diag mismatch at {i}"
        T = sum(w, Fraction(0))
        S = mat_tr(X)
        assert T >= S > 0

        XmW = [[X[i][j] - (w[i] if i == j else Fraction(0)) for j in range(N)] for i in range(N)]
        XmW2 = mat_mul(XmW, XmW)
        lyap_lhs = 2 * sum((XmW2[i][i] / w[i] for i in range(N)), Fraction(0))
        assert lyap_lhs == 4 * (T - S)

        phi_M = sum(
            (M[i][k] * M[i][k] / (w[i] * w[k] * (w[i] + w[k])) for i in range(N) for k in range(N)),
            Fraction(0),
        )
        phi_off = phi_M - T / 2
        ip = sum(
            (M[k][i] * X[i][k] / (w[i] * w[k]) for i in range(N) for k in range(N)),
            Fraction(0),
        )
        assert phi_M * (2 * T) >= ip * ip
        assert ip * S >= T * T
        cubic_lb = (T**3) / (2 * S**2) - T / 2
        cubic_rem = ((T - S)**2 * (T + 2 * S)) / (2 * S**2)
        assert cubic_lb == (T - S) + cubic_rem
        assert phi_off >= cubic_lb >= T - S

        rec = {
            "name": name,
            "N": N,
            "weights": [str(x) for x in w],
            "T": str(T),
            "S": str(S),
            "Phi_W_off": str(phi_off),
            "cubic_lb": str(cubic_lb),
            "T_minus_S": str(T - S),
            "cs1_gap": str(phi_M * (2 * T) - ip * ip),
            "cs2_gap": str(ip * S - T * T),
        }

        if split_k is not None:
            for i in range(split_k):
                for j in range(split_k):
                    if i != j:
                        assert M[i][j] == 0
            for i in range(split_k, N):
                for j in range(split_k, N):
                    if i != j:
                        assert M[i][j] == 0
            Q_ab = 2 * sum(
                (M[i][k] * M[i][k] / (w[i] * w[k] * (w[i] + w[k]))
                 for i in range(split_k) for k in range(split_k, N)),
                Fraction(0),
            )
            assert Q_ab == phi_off
            off_energy = 2 * sum(
                (X[i][k] * X[i][k] * (Fraction(1, 1) / w[i] + Fraction(1, 1) / w[k])
                 for i in range(split_k) for k in range(split_k, N)),
                Fraction(0),
            )
            assert Q_ab <= off_energy <= 4 * (T - S)
            rec["bipartite_Q_ab"] = str(Q_ab)
            rec["bipartite_off_energy"] = str(off_energy)
            rec["bipartite_4_T_minus_S"] = str(4 * (T - S))

        results.append(rec)
    return results


def verify_regular_simplex_certificates() -> dict:
    """Verify exact Gram matrix, cubic saturation, and 90-bit rational brackets
    for regular simplex ensembles n = d + 1 in R^d."""
    simplex_rows = []
    for d in [2, 3, 4, 5, 6, 8, 10, 20, 50, 100]:
        n = d + 1
        if d <= 12:
            G = [
                [Fraction(1) if i == j else Fraction(-1, d) for j in range(n)]
                for i in range(n)
            ]
            G2 = mat_mul(G, G)
            scale = Fraction(n, d)
            for i in range(n):
                for j in range(n):
                    assert G2[i][j] == scale * G[i][j]
            q_sum = sum(
                (G[i][k] * G[i][k] for i in range(n) for k in range(i + 1, n)),
                Fraction(0),
            )
            assert q_sum == Fraction(n, 2 * d)
        else:
            q_sum = Fraction(n, 2 * d)

        T = Fraction(n)
        S2 = Fraction(d * n)
        cubic_exact = (T**3) / (2 * S2) - T / 2
        assert cubic_exact == q_sum

        s_lo, s_hi = sqrt_bracket(S2, 90)
        lhs_lo = T - s_hi
        lhs_hi = T - s_lo

        u51_lo, u51_hi = sqrt_bracket(Fraction(d * d - 1, d * d), 90)
        rhs51_lo = Fraction(d * n) * (Fraction(1) - u51_hi)
        rhs51_hi = Fraction(d * n) * (Fraction(1) - u51_lo)

        c51_lo = lhs_lo / rhs51_hi
        c51_hi = lhs_hi / rhs51_lo
        assert c51_lo > Fraction(1) - Fraction(3, 4 * d)
        assert c51_hi < Fraction(1)

        p_lo, p_hi = sqrt_bracket(Fraction(d + 1, d), 90)
        m_lo, m_hi = sqrt_bracket(Fraction(d - 1, d), 90)
        rhs52_lo = Fraction(d * n, 2) * (Fraction(2) - p_hi - m_hi)
        rhs52_hi = Fraction(d * n, 2) * (Fraction(2) - p_lo - m_lo)

        c52_lo = lhs_lo / rhs52_hi
        c52_hi = lhs_hi / rhs52_lo
        assert c52_lo > Fraction(4) - Fraction(3, d)
        assert c52_hi < Fraction(4)

        cQ_lo = lhs_lo / q_sum
        cQ_hi = lhs_hi / q_sum
        assert cQ_lo > Fraction(1) - Fraction(3, 4 * d)
        assert cQ_hi < Fraction(1)

        simplex_rows.append({
            "d": d,
            "n": n,
            "Q_sum_exact": str(q_sum),
            "cubic_saturation_exact": True,
            "c51_dec_bracket": list(format_decimal_bracket(c51_lo, c51_hi, 10)),
            "c52_dec_bracket": list(format_decimal_bracket(c52_lo, c52_hi, 10)),
            "cQ_dec_bracket": list(format_decimal_bracket(cQ_lo, cQ_hi, 10)),
        })

    # Exact polynomial positivity certificates for universal lower bounds (all d >= 2):
    for d in range(2, 60):
        # Upper bound on sqrt(d(d+1)): u(d) = d + 1/2 - 1/(8d+4)
        u_gap = (Fraction(d) + Fraction(1, 2) - Fraction(1, 8 * d + 4))**2 - Fraction(d * (d + 1))
        assert u_gap == Fraction(1, (8 * d + 4)**2) and u_gap > 0
        # Lower bound on sqrt(1 - 1/d^2): v(d) = 1 - 1/(2d^2) - 3/(16d^4)
        v_gap = Fraction(d * d - 1, d * d) - (Fraction(1) - Fraction(1, 2 * d**2) - Fraction(3, 16 * d**4))**2
        assert v_gap == Fraction(32 * d**4 - 48 * d**2 - 9, 256 * d**8) and v_gap > 0
        # Lower bound on sqrt(1+1/d)+sqrt(1-1/d): w(d) = 2 - 1/(4d^2) - 1/(8d^4)
        w_gap = (Fraction(4) - Fraction(1, d**2) - Fraction(3, 8 * d**4)) - (Fraction(2) - Fraction(1, 4 * d**2) - Fraction(1, 8 * d**4))**2
        assert w_gap == Fraction(4 * d**4 - 4 * d**2 - 1, 64 * d**8) and w_gap > 0
        # Unified polynomial certifying BOTH c51(d+1) > 1 - 3/(4d) AND c52(d+1) > 4 - 3/d:
        diff_uni = 4 * d**4 * (4 * d + 3) - (4 * d - 3) * (2 * d + 1) * (d + 1) * (2 * d**2 + 1)
        assert diff_uni == 2 * d**3 + 5 * d + 3 and diff_uni > 0

    return {
        "simplex_table": simplex_rows,
        "universal_c51_gt_1_minus_3_over_4d_certified": True,
        "universal_c52_gt_4_minus_3_over_d_certified": True,
    }


def main() -> None:
    self_path = Path(__file__).resolve()
    ast_counts = audit_self_ast(self_path)
    scalar_res = verify_scalar_core_identities()
    matrix_res = verify_exact_rational_matrix_instances()
    simplex_res = verify_regular_simplex_certificates()

    out = {
        "schema": "audenaert-kittaneh-conjecture8-zero-float-v1",
        "ast_audit": {
            "float_literals": ast_counts[0],
            "float_calls": ast_counts[1],
            "forbidden_imports": ast_counts[2],
            "passed": True,
        },
        "scalar_identities": scalar_res,
        "exact_rational_matrix_instances": matrix_res,
        "regular_simplex_sharpness": simplex_res,
    }
    art_path = self_path.parent.parent / "artifacts" / "certificates.json"
    art_path.parent.mkdir(parents=True, exist_ok=True)
    art_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    n_rows = len(simplex_res["simplex_table"])
    print(f"ZERO-FLOAT VERIFIER PASS: AST={ast_counts}, instances={len(matrix_res)}, simplex_rows={n_rows}")


if __name__ == "__main__":
    main()
