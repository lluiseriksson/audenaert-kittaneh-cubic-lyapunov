"""Independent complex-matrix and high-precision verification suite for
Audenaert-Kittaneh (2012/2017) Conjecture 8 (Eqs. 51 and 52) and all
companion theorems (Master Cubic-Lyapunov inequality, Block-Lyapunov binary
bound, exact classical-quantum separation, equality characterization, and
regular-simplex sharpness).
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
from scipy.linalg import eigh, svdvals

REPO_ROOT = Path(__file__).resolve().parent.parent


def tr_norm(X: np.ndarray) -> float:
    return float(np.sum(svdvals(X)))


def tr_sqrt_sum_sq(As: list[np.ndarray]) -> float:
    S = sum((A @ A for A in As), np.zeros_like(As[0]))
    S = 0.5 * (S + S.conj().T)
    eigs = np.clip(eigh(S, eigvals_only=True), 0.0, None)
    return float(np.sum(np.sqrt(eigs)))


def Q_harmonic(A: np.ndarray, B: np.ndarray) -> float:
    wa, Va = eigh(0.5 * (A + A.conj().T))
    wb, Vb = eigh(0.5 * (B + B.conj().T))
    wa = np.clip(wa, 0.0, None)
    wb = np.clip(wb, 0.0, None)
    O2 = np.abs(Va.conj().T @ Vb) ** 2
    denom = wa[:, None] + wb[None, :]
    K = np.where(denom > 1e-15, 2.0 * wa[:, None] * wb[None, :] / np.where(denom > 1e-15, denom, 1.0), 0.0)
    return float(np.sum(K * O2))


def random_complex_psd(rng: np.random.Generator, d: int, rank: int | None = None, log_span: float = 4.0) -> np.ndarray:
    r = d if rank is None else rank
    eigs = 10.0 ** rng.uniform(-log_span, 0.0, size=r)
    Z = rng.standard_normal((d, r)) + 1j * rng.standard_normal((d, r))
    Q, _ = np.linalg.qr(Z)
    M = (Q * eigs) @ Q.conj().T
    return 0.5 * (M + M.conj().T)


def regular_simplex_projectors(d: int) -> list[np.ndarray]:
    """Return n = d + 1 rank-1 projectors in R^d with pairwise overlap 1/d^2."""
    n = d + 1
    P_orth = np.eye(n) - np.ones((n, n)) / n
    U, _, _ = np.linalg.svd(P_orth)
    V = U[:, :d] * np.sqrt(n / d)  # rows are unit vectors with <v_i, v_j> = -1/d
    return [np.outer(V[i], V[i]) for i in range(n)]


# --- 1. Zero-float verifier replay & determinism ---

def test_zero_float_verifier_replays_cleanly():
    cert_path = REPO_ROOT / "artifacts" / "certificates.json"
    before = cert_path.read_text(encoding="utf-8") if cert_path.exists() else None
    proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "python" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST=(0, 0, 0)" in proc.stdout
    after = cert_path.read_text(encoding="utf-8")
    if before is not None:
        assert before == after
    data = json.loads(after)
    assert data["ast_audit"]["passed"] is True
    assert data["regular_simplex_sharpness"]["universal_c51_gt_1_minus_3_over_4d_certified"] is True
    assert data["regular_simplex_sharpness"]["universal_c52_gt_4_minus_3_over_d_certified"] is True


# --- 2. Theorem 1: Master Cubic-Lyapunov Inequality on general complex PSD matrices ---

@pytest.mark.parametrize("N", [2, 3, 5, 8])
def test_master_cubic_lyapunov_complex_psd(N: int):
    rng = np.random.default_rng(100 + N)
    for _ in range(150):
        r = int(rng.integers(1, N + 1))
        X = random_complex_psd(rng, N, rank=r, log_span=3.0)
        w = 10.0 ** rng.uniform(-2.0, 1.0, size=N)
        M = X @ X
        T = float(np.sum(np.diag(M).real / w))
        S = float(np.trace(X).real)
        Wmat = np.outer(w, w) * (w[:, None] + w[None, :])
        phi_M = float(np.sum((np.abs(M) ** 2) / Wmat))
        # CS1: phi_M * (2 T) >= Tr(W^-1 M W^-1 X)^2
        Winv = 1.0 / w
        ip = float(np.real(np.sum(M * (X.T) * np.outer(Winv, Winv))))
        assert phi_M * (2.0 * T) >= ip * ip - 1e-10 * (phi_M * 2.0 * T + 1.0)
        # CS2: ip * S >= T^2
        assert ip * S >= T * T - 1e-10 * (ip * S + 1.0)
        # Master cubic inequality
        cubic_lb = (T ** 3) / (2.0 * S * S) - 0.5 * T
        assert phi_M - 0.5 * T >= cubic_lb - 1e-10 * (phi_M + 1.0)
        assert cubic_lb >= (T - S) - 1e-10 * (abs(T) + 1.0)


@pytest.mark.parametrize("d", [2, 3, 4, 6, 10])
def test_cubic_equality_on_regular_simplices(d: int):
    As = regular_simplex_projectors(d)
    n = d + 1
    T = sum(float(np.trace(A)) for A in As)
    S = tr_sqrt_sum_sq(As)
    Q_sum = sum(Q_harmonic(As[i], As[j]) for i in range(n) for j in range(i + 1, n))
    cubic_lb = (T ** 3) / (2.0 * S * S) - 0.5 * T
    assert abs(Q_sum - cubic_lb) < 1e-12
    assert abs(Q_sum - n / (2.0 * d)) < 1e-12


def test_cubic_equality_on_complex_mubs_and_block_frames():
    # Complete set of 3 Mutually Unbiased Bases (MUBs) in C^2: 6 rank-1 projectors (tight frame, r^2 = 3)!
    b0 = [np.array([1, 0], complex), np.array([0, 1], complex)]
    b1 = [np.array([1, 1], complex) / np.sqrt(2), np.array([1, -1], complex) / np.sqrt(2)]
    b2 = [np.array([1, 1j], complex) / np.sqrt(2), np.array([1, -1j], complex) / np.sqrt(2)]
    vecs = b0 + b1 + b2
    As = [np.outer(v, v.conj()) for v in vecs]
    T = sum(float(np.trace(A).real) for A in As)
    S = tr_sqrt_sum_sq(As)
    Q_sum = sum(Q_harmonic(As[i], As[j]) for i in range(6) for j in range(i + 1, 6))
    cubic_lb = (T ** 3) / (2.0 * S * S) - 0.5 * T
    assert abs(Q_sum - cubic_lb) < 1e-12
    # Two-scale block tight frame (weight w1=2 on R^2 simplex + weight w2=5 on orthogonal R^2 simplex)
    # Wait: equality holds when W^-1/2 X W^-1/2 = r P with P W = W P (same redundancy r across all weight blocks!).
    A_s1 = [2.0 * np.block([[P, np.zeros((2, 2))], [np.zeros((2, 2)), np.zeros((2, 2))]]) for P in regular_simplex_projectors(2)]
    A_s2 = [5.0 * np.block([[np.zeros((2, 2)), np.zeros((2, 2))], [np.zeros((2, 2)), P]]) for P in regular_simplex_projectors(2)]
    As_blk = A_s1 + A_s2
    T2 = sum(float(np.trace(A).real) for A in As_blk)
    S2 = tr_sqrt_sum_sq(As_blk)
    Q2 = sum(Q_harmonic(As_blk[i], As_blk[j]) for i in range(6) for j in range(i + 1, 6))
    cubic2 = (T2 ** 3) / (2.0 * S2 * S2) - 0.5 * T2
    assert abs(Q2 - cubic2) < 1e-12


# --- 3. Theorem 2 & 3: Audenaert-Kittaneh Eqs. (51) and (52) on complex PSD tuples ---

@pytest.mark.parametrize("n,d", [(2, 2), (2, 5), (3, 2), (3, 4), (4, 3), (5, 4), (6, 3)])
def test_conjecture8_eq51_and_eq52_complex_tuples(n: int, d: int):
    rng = np.random.default_rng(1000 + 31 * n + d)
    for _ in range(80):
        As = [random_complex_psd(rng, d, rank=int(rng.integers(1, d + 1))) for _ in range(n)]
        T = sum(float(np.trace(A).real) for A in As)
        S = tr_sqrt_sum_sq(As)
        assert S <= T + 1e-11
        assert T <= np.sqrt(n) * S + 1e-11
        Q_sum = sum(Q_harmonic(As[i], As[j]) for i in range(n) for j in range(i + 1, n))
        rhs51 = sum(
            float(np.trace(As[i] + As[j]).real) - tr_norm(As[i] - As[j])
            for i in range(n) for j in range(i + 1, n)
        )
        rhs52 = sum(
            float(np.trace(As[i] + As[j]).real) - tr_sqrt_sum_sq([As[i], As[j]])
            for i in range(n) for j in range(i + 1, n)
        )
        cubic_lb = (T ** 3) / (2.0 * S * S) - 0.5 * T
        assert T - S <= cubic_lb + 1e-11
        assert cubic_lb <= Q_sum + 1e-11 * (T + 1.0)
        assert Q_sum <= rhs51 + 1e-11 * (T + 1.0)
        assert Q_sum <= 4.0 * rhs52 + 1e-11 * (T + 1.0)
        # Direct Eqs. (51) and (52)
        assert T - S <= rhs51 + 1e-11 * (T + 1.0)
        assert T - S <= 4.0 * rhs52 + 1e-11 * (T + 1.0)


@pytest.mark.parametrize("d", [2, 3, 5, 8])
def test_binary_chain_and_block_lyapunov_bound(d: int):
    rng = np.random.default_rng(500 + d)
    for _ in range(120):
        A = random_complex_psd(rng, d, rank=int(rng.integers(1, d + 1)))
        B = random_complex_psd(rng, d, rank=int(rng.integers(1, d + 1)))
        q = Q_harmonic(A, B)
        lhs2 = float(np.trace(A + B).real) - tr_sqrt_sum_sq([A, B])
        rhs2 = float(np.trace(A + B).real) - tr_norm(A - B)
        # Theorem 4 exact two-sided chain: (1/4) Q(A, B) <= lhs2 <= (1/2) rhs2
        assert 0.25 * q <= lhs2 + 1e-11 * (float(np.trace(A + B).real) + 1.0)
        assert lhs2 <= 0.5 * rhs2 + 1e-11 * (float(np.trace(A + B).real) + 1.0)
        # Parseval bound: Q(A, B) <= rhs2
        assert q <= rhs2 + 1e-11 * (float(np.trace(A + B).real) + 1.0)


def test_binary_block_lyapunov_contraction_step_directly():
    """Directly verify X_A W_A^{-2} X_A <= I_A and Q(A,B) <= 2 Tr(W_A^-1 C C* + W_B^-1 C* C) <= 4(T - S)."""
    rng = np.random.default_rng(888)
    for _ in range(80):
        na, nb = 3, 4
        d = 4
        A = random_complex_psd(rng, d, rank=na)
        B = random_complex_psd(rng, d, rank=nb)
        wa, Va = eigh(A)
        wb, Vb = eigh(B)
        idx_a = wa > 1e-10
        idx_b = wb > 1e-10
        wa, Va = wa[idx_a], Va[:, idx_a]
        wb, Vb = wb[idx_b], Vb[:, idx_b]
        na_, nb_ = len(wa), len(wb)
        E = (wa[:, None] * wb[None, :]) * (Va.conj().T @ Vb)
        M = np.block([[np.diag(wa ** 2), E], [E.conj().T, np.diag(wb ** 2)]])
        M = 0.5 * (M + M.conj().T)
        ev, U = eigh(M)
        X = (U * np.sqrt(np.clip(ev, 0.0, None))) @ U.conj().T
        XA = X[:na_, :na_]
        XB = X[na_:, na_:]
        C = X[:na_, na_:]
        # Contraction checks: X_A W_A^{-2} X_A <= I and X_B W_B^{-2} X_B <= I
        eig_ca = eigh(XA @ np.diag(1.0 / (wa ** 2)) @ XA, eigvals_only=True)
        eig_cb = eigh(XB @ np.diag(1.0 / (wb ** 2)) @ XB, eigvals_only=True)
        assert float(np.max(eig_ca)) <= 1.0 + 1e-10
        assert float(np.max(eig_cb)) <= 1.0 + 1e-10
        off_en = 2.0 * float(np.real(np.trace(np.diag(1.0 / wa) @ (C @ C.conj().T)) + np.trace(np.diag(1.0 / wb) @ (C.conj().T @ C))))
        q_ab = Q_harmonic(A, B)
        lhs2 = float(np.sum(wa) + np.sum(wb) - np.trace(X).real)
        assert q_ab <= off_en + 1e-10
        assert off_en <= 4.0 * lhs2 + 1e-10


# --- 4. Theorem 5: Classical-Quantum Separation (c_comm = 1/2, c'_comm = 1) ---

@pytest.mark.parametrize("n", [2, 3, 5, 10])
def test_commuting_constants_half_and_one(n: int):
    rng = np.random.default_rng(2000 + n)
    for _ in range(200):
        # Commuting PSD matrices = simultaneous unitary conjugation of nonnegative diagonals
        d = 6
        U, _ = np.linalg.qr(rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)))
        diags = [10.0 ** rng.uniform(-4.0, 0.0, size=d) for _ in range(n)]
        As = [(U * dg) @ U.conj().T for dg in diags]
        T = sum(float(np.sum(dg)) for dg in diags)
        S = tr_sqrt_sum_sq(As)
        rhs51 = sum(float(np.sum(np.abs(diags[i] + diags[j]) - np.abs(diags[i] - diags[j]))) for i in range(n) for j in range(i + 1, n))
        rhs52 = sum(float(np.sum(diags[i] + diags[j] - np.sqrt(diags[i]**2 + diags[j]**2))) for i in range(n) for j in range(i + 1, n))
        assert T - S <= 0.5 * rhs51 + 1e-11
        assert T - S <= 1.0 * rhs52 + 1e-11


def test_quantum_exceeds_classical_ceilings():
    """Verify strict 2x and 4x quantum-classical separation already at n=3, d=2."""
    As = regular_simplex_projectors(2)  # n = 3 in R^2
    T = 3.0
    S = tr_sqrt_sum_sq(As)
    rhs51 = sum(2.0 - tr_norm(As[i] - As[j]) for i in range(3) for j in range(i + 1, 3))
    rhs52 = sum(2.0 - tr_sqrt_sum_sq([As[i], As[j]]) for i in range(3) for j in range(i + 1, 3))
    assert (T - S) / rhs51 > 0.6848 > 0.5  # strictly violates c_comm = 1/2
    assert (T - S) / rhs52 > 2.6927 > 1.0  # strictly violates c'_comm = 1


# --- 5. High-precision 60-digit mpmath verification & Negative Controls ---

def test_high_precision_mpmath_simplex_and_asymptotics():
    mp.mp.dps = 60
    cert = json.loads((REPO_ROOT / "artifacts" / "certificates.json").read_text(encoding="utf-8"))
    for row in cert["regular_simplex_sharpness"]["simplex_table"]:
        d = mp.mpf(row["d"])
        lhs = (d + 1) - mp.sqrt(d * (d + 1))
        rhs51 = d * (d + 1) * (1 - mp.sqrt(1 - 1 / (d * d)))
        rhs52 = (d * (d + 1) / 2) * (2 - mp.sqrt(1 + 1 / d) - mp.sqrt(1 - 1 / d))
        c51 = lhs / rhs51
        c52 = lhs / rhs52
        lo51, hi51 = mp.mpf(row["c51_dec_bracket"][0]), mp.mpf(row["c51_dec_bracket"][1])
        lo52, hi52 = mp.mpf(row["c52_dec_bracket"][0]), mp.mpf(row["c52_dec_bracket"][1])
        assert lo51 <= c51 <= hi51
        assert lo52 <= c52 <= hi52
        assert c51 > 1 - mp.mpf(3) / (4 * d)
        assert c52 > 4 - mp.mpf(3) / d


def test_negative_control_any_c_lt_1_and_cprime_lt_4_fail():
    """Negative control: for any eps > 0, regular simplex with d > 3/eps violates c = 1 - eps and c' = 4 - eps."""
    mp.mp.dps = 50
    for eps_str in ["0.1", "0.01", "0.001"]:
        eps = mp.mpf(eps_str)
        d51 = int(mp.ceil(1 / eps)) + 1
        d52 = int(mp.ceil(4 / eps)) + 1
        c51 = ((d51 + 1) - mp.sqrt(d51 * (d51 + 1))) / (d51 * (d51 + 1) * (1 - mp.sqrt(1 - mp.mpf(1) / (d51 * d51))))
        c52 = ((d52 + 1) - mp.sqrt(d52 * (d52 + 1))) / ((d52 * (d52 + 1) / 2) * (2 - mp.sqrt(1 + mp.mpf(1) / d52) - mp.sqrt(1 - mp.mpf(1) / d52)))
        assert c51 > 1 - eps
        assert c52 > 4 - eps


def test_negative_control_binary_constants_sharp():
    """Negative control: c(2) < 1/2 fails on commuting scalars; Q <= alpha * lhs2 with alpha < 4 fails on near-orthogonal rank-1."""
    # c(2) -> 1/2 on A = 1, B = delta
    delta = 1e-6
    ratio_c2 = (1.0 + delta - np.sqrt(1.0 + delta**2)) / (2.0 * delta)
    assert ratio_c2 > 0.499999
    # Q / lhs2 -> 4 on rank-1 projectors with overlap eps
    eps = 1e-4
    q = eps**2
    lhs2 = 2.0 - np.sqrt(1.0 + eps) - np.sqrt(1.0 - eps)
    assert q / lhs2 > 3.999999


def test_infinite_dimensional_truncation_monotonicity():
    """Verify trace-class truncation monotonicity on an exponentially decaying rank-40 operator tuple."""
    rng = np.random.default_rng(4242)
    D = 40
    As_full = []
    for _ in range(4):
        U, _ = np.linalg.qr(rng.standard_normal((D, D)) + 1j * rng.standard_normal((D, D)))
        spec = np.array([0.7 ** k for k in range(D)])
        As_full.append((U * spec) @ U.conj().T)
    S_prev = 0.0
    Q_prev = 0.0
    for K in [2, 5, 10, 20, 40]:
        As_K = []
        for A in As_full:
            w, V = eigh(A)
            idx = np.argsort(w)[::-1][:K]
            As_K.append((V[:, idx] * w[idx]) @ V[:, idx].conj().T)
        S_K = tr_sqrt_sum_sq(As_K)
        Q_K = sum(Q_harmonic(As_K[i], As_K[j]) for i in range(4) for j in range(i + 1, 4))
        assert S_K >= S_prev - 1e-11
        assert Q_K >= Q_prev - 1e-11
        S_prev, Q_prev = S_K, Q_K
        T_K = sum(float(np.trace(A).real) for A in As_K)
        assert T_K - S_K <= Q_K + 1e-11


def test_povm_sandwich_with_pretty_good_measurement():
    """Verify T - S <= P_err^* <= P_err^PGM <= 2 * sum_{j<k} (Tr(A_j+A_k) - ||A_j - A_k||_1)."""
    rng = np.random.default_rng(909)
    for n, d in [(3, 2), (4, 3), (5, 4)]:
        for _ in range(30):
            As = [random_complex_psd(rng, d) for _ in range(n)]
            tot = sum(float(np.trace(A).real) for A in As)
            As = [A / tot for A in As]
            T = 1.0
            S = tr_sqrt_sum_sq(As)
            # Pretty Good Measurement: M_j = Sigma^{-1/2} A_j Sigma^{-1/2}
            Sigma = sum(As, np.zeros((d, d), complex))
            w, V = eigh(Sigma)
            inv_sq = (V * np.where(w > 1e-14, 1.0 / np.sqrt(np.maximum(w, 1e-14)), 0.0)) @ V.conj().T
            P_succ_pgm = sum(float(np.real(np.trace(inv_sq @ A @ inv_sq @ A))) for A in As)
            P_err_pgm = 1.0 - P_succ_pgm
            rhs51 = sum(float(np.trace(As[i] + As[j]).real) - tr_norm(As[i] - As[j]) for i in range(n) for j in range(i + 1, n))
            assert T - S <= P_err_pgm + 1e-10
            assert T - S <= rhs51 + 1e-10
            assert P_err_pgm <= 2.0 * rhs51 + 1e-10
