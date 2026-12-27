# SPDX-License-Identifier: Apache-2.0
"""Independent numerical and exact-rational verification for:
Exact Graph Optimization of Holevo Information and Counterexamples to Pairwise Fidelity Monotonicity.

Uses Python 3.10+ standard library only (no NumPy/SciPy dependency required).
"""
from __future__ import annotations

import cmath
from fractions import Fraction
import math
import random

if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")


def assert_close(a: float, b: float, tol: float = 1e-10, label: str = "") -> None:
    err = abs(a - b)
    assert err <= tol, f"{label}: |{a} - {b}| = {err} > {tol}"


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(m)] for i in range(n)]


def mat_transpose(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_conj_transpose(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def jacobi_eigh_real(A, tol: float = 1e-15, max_sweeps: int = 200):
    """Real symmetric Jacobi eigensolver returning (sorted eigenvalues, eigenvector matrix U)
    such that A = U diag(w) U^T."""
    n = len(A)
    M = [[float(A[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app, aqq = M[p][p], M[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.hypot(1.0, tau)), tau)
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = M[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        mrp, mrq = M[r][p], M[r][q]
                        M[r][p] = M[p][r] = c * mrp - s * mrq
                        M[r][q] = M[q][r] = s * mrp + c * mrq
                for r in range(n):
                    vrp, vrq = V[r][p], V[r][q]
                    V[r][p] = c * vrp - s * vrq
                    V[r][q] = s * vrp + c * vrq
        if max_off <= tol:
            break
    pairs = sorted(((M[i][i], [V[r][i] for r in range(n)]) for i in range(n)), key=lambda x: x[0])
    w = [p[0] for p in pairs]
    U = [[pairs[j][1][i] for j in range(n)] for i in range(n)]
    return w, U


def herm_eigenvalues(H):
    """Eigenvalues of an n x n complex Hermitian matrix via its 2n x 2n real representation."""
    n = len(H)
    R = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            z = complex(H[i][j])
            R[i][j] = z.real
            R[i + n][j + n] = z.real
            R[i][j + n] = -z.imag
            R[i + n][j] = z.imag
    w, _ = jacobi_eigh_real(R)
    # Every eigenvalue appears with multiplicity 2.
    out = []
    for k in range(0, 2 * n, 2):
        assert_close(w[k], w[k + 1], tol=1e-10, label="Hermitian doubling")
        out.append(0.5 * (w[k] + w[k + 1]))
    return out


def vn_entropy_eigs(eigs) -> float:
    s = 0.0
    for lam in eigs:
        assert lam >= -1e-11, f"Negative eigenvalue {lam}"
        if lam > 1e-15:
            s -= lam * math.log(lam)
    return s


def vn_entropy_real(A) -> float:
    w, _ = jacobi_eigh_real(A)
    return vn_entropy_eigs(w)


def vn_entropy_herm(H) -> float:
    return vn_entropy_eigs(herm_eigenvalues(H))


def mat_exp_real_sym(K):
    w, U = jacobi_eigh_real(K)
    n = len(K)
    ew = [math.exp(x) for x in w]
    return [[sum(U[i][r] * ew[r] * U[j][r] for r in range(n)) for j in range(n)] for i in range(n)]


def mat_log_real_pd(G):
    w, U = jacobi_eigh_real(G)
    assert all(x > 0 for x in w), f"Non-positive spectrum {w}"
    n = len(G)
    lw = [math.log(x) for x in w]
    return [[sum(U[i][r] * lw[r] * U[j][r] for r in range(n)) for j in range(n)] for i in range(n)]


def trace_norm_complex(M) -> float:
    """Trace norm ||M||_1 = sum sigma_i(M) via eigenvalues of M^H M."""
    MtM = mat_mul(mat_conj_transpose(M), M)
    eigs = herm_eigenvalues(MtM)
    return sum(math.sqrt(max(0.0, x)) for x in eigs)


def check_uniform_gram(overlap: Fraction, roots, purity: Fraction):
    """Compare det(t I - G) with the proposed factored cubic over Q, including multiplicities."""
    G = [[(Fraction(1) if i == j else overlap) / 3 for j in range(3)] for i in range(3)]
    (a, b, c), (_, d, e), (_, _, f) = G
    trace = a + d + f
    minors = a*d + a*f + d*f - b*b - c*c - e*e
    det = a*d*f + 2*b*c*e - a*e*e - d*c*c - f*b*b
    x, y, z = roots
    assert trace == 1 and min(roots) >= 0
    assert (trace, minors, det) == (x+y+z, x*y+x*z+y*z, x*y*z), (overlap, roots)
    assert sum(v*v for row in G for v in row) == sum(v*v for v in roots) == purity
    return [[float(v) for v in row] for row in G]


def check_proof_examples():
    """Regression cases for the trace phase, strict feasibility and dimension restriction."""
    for z in (0.25j, 0.15 - 0.2j, 0j):
        # Gamma_12 = z, Gamma_21 = conjugate(z), K_12 = 1.
        t = z / abs(z) if z else 0j
        assert_close(z.conjugate() * t, abs(z), 1e-15, "aligned trace product")

    for floors in ([], [-3.0], [0.0], [0.75]):
        eps = (1 - max([0.0, *floors])) / 2
        n = 2 if floors else 1
        G0 = [[(1.0 if i == j else 1 - eps) / n for j in range(n)] for i in range(n)]
        assert min(jacobi_eigh_real(G0)[0]) >= eps / n - 1e-14 > 0
        assert all(1 - eps > c for c in floors)

    # The nonnegative rank-two example has two repeated rays and one orthogonal ray.
    G = [[1/3, 1/3, 0.0], [1/3, 1/3, 0.0], [0.0, 0.0, 1/3]]
    assert_close(vn_entropy_real(G), vn_entropy_eigs([2/3, 1/3]), 1e-13, "rank cap")
    assert vn_entropy_real(G) < math.log(2)
    print("PASS: complex phase, strict feasibility and rank-two examples.")


def check_jozsa_schlienz_D1_D2():
    """Check the two matrix examples in Theorem 4."""
    G_plus = check_uniform_gram(Fraction(1, 4), (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
                                Fraction(3, 8))
    G_minus = check_uniform_gram(Fraction(-1, 4), (Fraction(1, 6), Fraction(5, 12), Fraction(5, 12)),
                                 Fraction(3, 8))
    S_plus = vn_entropy_real(G_plus)
    S_minus = vn_entropy_real(G_minus)
    S_plus_exact = 1.5 * math.log(2.0)
    S_minus_exact = math.log(12.0) - (1 / 6) * math.log(2.0) - (5 / 6) * math.log(5.0)
    assert_close(S_plus, S_plus_exact, 1e-13, "S(G+)")
    assert_close(S_minus, S_minus_exact, 1e-13, "S(G-)")

    # Verify off-diagonal entry of log(G+) is (log 2)/3 > 0
    K_plus = mat_log_real_pd(G_plus)
    for i in range(3):
        for j in range(3):
            if i != j:
                assert_close(K_plus[i][j], math.log(2.0) / 3.0, 1e-13, "log(G+) off-diag")
                assert K_plus[i][j] > 0.0

    print(f"D1 (+1/4): spectrum=(1/2, 1/4, 1/4), purity=3/8, S = {S_plus:.10f} nats, (log G+)_ij = {math.log(2)/3:.10f}")
    print(f"D2 (-1/4): spectrum=(1/6, 5/12, 5/12), purity=3/8, S = {S_minus:.10f} nats")


def check_capacity_increase():
    """Verify the Mercedes-Benz (-1/2) -> deformed (+5/8) strict Holevo capacity increase."""
    # Exact Mercedes-Benz states in C^2
    mb = [
        [1.0 + 0j, 0.0 + 0j],
        [-0.5 + 0j, math.sqrt(3.0) / 2.0 + 0j],
        [-0.5 + 0j, -math.sqrt(3.0) / 2.0 + 0j],
    ]
    for i in range(3):
        assert_close(sum(abs(z) ** 2 for z in mb[i]), 1.0, 1e-14, "mb unit")
        for j in range(3):
            if i != j:
                ip = sum(mb[i][k].conjugate() * mb[j][k] for k in range(2))
                assert_close(ip.real, -0.5, 1e-14, "mb overlap re")
                assert_close(ip.imag, 0.0, 1e-14, "mb overlap im")

    # Exact deformed states in C^3 with pairwise inner products +5/8
    G_def = [[1.0 if i == j else 5.0 / 8.0 for j in range(3)] for i in range(3)]
    w_def, U_def = jacobi_eigh_real(G_def)
    # States psi_i(k) = sqrt(w_k) * U[i][k]
    def_states = [[math.sqrt(w_def[k]) * U_def[i][k] + 0j for k in range(3)] for i in range(3)]
    for i in range(3):
        assert_close(sum(abs(z) ** 2 for z in def_states[i]), 1.0, 1e-14, "def unit")
        for j in range(3):
            if i != j:
                ip = sum(def_states[i][k].conjugate() * def_states[j][k] for k in range(3))
                assert_close(ip.real, 5.0 / 8.0, 1e-14, "def overlap re")

    # Exact rational spectra and purities at uniform prior
    check_uniform_gram(Fraction(-1, 2), (Fraction(1, 2), Fraction(1, 2), Fraction(0)), Fraction(1, 2))
    check_uniform_gram(Fraction(5, 8), (Fraction(3, 4), Fraction(1, 8), Fraction(1, 8)), Fraction(19, 32))

    C_mb = math.log(2.0)
    C_def = math.log(2.0) + 0.25 * math.log(32.0 / 27.0)
    gain_nats = 0.25 * math.log(32.0 / 27.0)
    gain_bits = gain_nats / math.log(2.0)

    # Dense simplex sweep confirming uniform prior achieves exact capacity for both
    max_mb = 0.0
    max_def = 0.0
    N = 60
    for a in range(N + 1):
        for b in range(N + 1 - a):
            c = N - a - b
            p = (a / N, b / N, c / N)
            rho_mb = [[sum(p[i] * mb[i][r] * mb[i][s].conjugate() for i in range(3)) for s in range(2)] for r in range(2)]
            rho_def = [[sum(p[i] * def_states[i][r] * def_states[i][s].conjugate() for i in range(3)) for s in range(3)] for r in range(3)]
            s_mb = vn_entropy_herm(rho_mb)
            s_def = vn_entropy_herm(rho_def)
            assert s_mb <= C_mb + 1e-12
            assert s_def <= C_def + 1e-12
            max_mb = max(max_mb, s_mb)
            max_def = max(max_def, s_def)
    assert_close(max_mb, C_mb, 1e-12, "mb capacity")
    assert_close(max_def, C_def, 1e-12, "def capacity")

    print(f"Capacity increase (1/2 -> 5/8): C_MB = {C_mb:.10f}, C_def = {C_def:.10f}, "
          f"gain = {gain_nats:.10f} nats ({gain_bits:.10f} bits)")


def check_four_state_cycle():
    """Verify H(t), |H(t)|, and exact Gibbs optimizer G_*(t) on the 4-cycle for t in (0, 1/2)."""
    A = [
        [0, 1, 0, -1],
        [1, 0, 1, 0],
        [0, 1, 0, 1],
        [-1, 0, 1, 0],
    ]
    absA = [[abs(x) for x in row] for row in A]
    opp = [
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
    ]
    print("Four-state signed 4-cycle comparison: S(|H(t)|) < S(H(t)) < S(G_*(t))")
    for t in [0.1, 0.2, 0.25, 0.3, 0.4, 0.45, 0.49]:
        H = [[0.25 * ((1.0 if i == j else 0.0) + t * A[i][j]) for j in range(4)] for i in range(4)]
        absH = [[0.25 * ((1.0 if i == j else 0.0) + t * absA[i][j]) for j in range(4)] for i in range(4)]
        Gstar = [[0.25 * ((1.0 if i == j else 0.0) + t * absA[i][j] + (t * t) * opp[i][j]) for j in range(4)] for i in range(4)]
        wH, _ = jacobi_eigh_real(H)
        wAbs, _ = jacobi_eigh_real(absH)
        wG, _ = jacobi_eigh_real(Gstar)
        assert min(wH) > 0 and min(wAbs) > 0 and min(wG) > 0
        SH = vn_entropy_eigs(wH)
        SAbs = vn_entropy_eigs(wAbs)
        SG = vn_entropy_eigs(wG)
        SG_closed = math.log(4.0) - (1.0 + t) * math.log(1.0 + t) - (1.0 - t) * math.log(1.0 - t)
        assert_close(SG, SG_closed, 1e-13, f"S(G*({t}))")
        assert SAbs < SH < SG, f"Ordering failed at t={t}: {SAbs}, {SH}, {SG}"
        # Dual certificate at K = (1/2) log((1+t)/(1-t)) * |A|
        beta = 0.5 * math.log((1.0 + t) / (1.0 - t))
        K = [[beta * absA[i][j] for j in range(4)] for i in range(4)]
        eK = mat_exp_real_sym(K)
        tr_eK = sum(eK[i][i] for i in range(4))
        assert_close(tr_eK, 4.0 / (1.0 - t * t), 1e-12, f"Tr exp K at t={t}")
        for i in range(4):
            for j in range(4):
                assert_close(eK[i][j] / tr_eK, Gstar[i][j], 1e-13, "Gibbs realization")
                if opp[i][j]:
                    assert Gstar[i][j] > absH[i][j] == 0
        dual_val = math.log(tr_eK) - 2.0 * beta * t
        assert_close(dual_val, SG, 1e-13, f"dual optimality at t={t}")
        print(f"  t={t:4.2f}  S(|H|)={SAbs:.10f}  S(H)={SH:.10f}  S(G*)={SG:.10f}  "
              f"S(H)-S(|H|)={SH - SAbs:.10f}  S(G*)-S(H)={SG - SH:.10f}")


def solve_dual_coordinate(p, edges, iters: int = 400):
    """Pure-Python dual optimizer for min_K log Tr(e^K) - sum p_i K_ii - 2 sum b_ij K_ij (K_ij >= 0)."""
    n = len(p)
    b = [math.sqrt(p[i] * p[j]) * c for i, j, c in edges]
    # Parameterize K: diagonal d[0..n-2] (d[n-1] = 0), edge weights w[0..m-1] >= 0.
    d = [math.log(p[i] / p[-1]) for i in range(n - 1)]
    w = [0.0 for _ in edges]

    def build_K(d_vec, w_vec):
        K = [[0.0] * n for _ in range(n)]
        for i in range(n - 1):
            K[i][i] = d_vec[i]
        for (i, j, _), val in zip(edges, w_vec):
            K[i][j] = K[j][i] = val
        return K

    def eval_obj_grad(d_vec, w_vec):
        K = build_K(d_vec, w_vec)
        eig, U = jacobi_eigh_real(K)
        shift = max(eig)
        ew = [math.exp(x - shift) for x in eig]
        Z = sum(ew)
        logZ = shift + math.log(Z)
        prob = [x / Z for x in ew]
        G = [[sum(U[i][r] * prob[r] * U[j][r] for r in range(n)) for j in range(n)] for i in range(n)]
        obj = logZ - sum(p[i] * K[i][i] for i in range(n)) - 2.0 * sum(bv * wv for bv, wv in zip(b, w_vec))
        gd = [G[i][i] - p[i] for i in range(n - 1)]
        gw = [2.0 * (G[i][j] - bv) for (i, j, _), bv in zip(edges, b)]
        return obj, gd, gw, G, K, logZ

    # Projected gradient with Barzilai-Borwein step & Armijo backtracking
    obj, gd, gw, G, K, logZ = eval_obj_grad(d, w)
    step = 1.0
    for _ in range(iters):
        proj_norm = max(
            max((abs(x) for x in gd), default=0.0),
            max((abs(min(wv, g)) for wv, g in zip(w, gw)), default=0.0),
        )
        if proj_norm < 1e-8:
            break
        # Backtracking line search
        cur_step = step
        while cur_step > 1e-14:
            dn = [dv - cur_step * g for dv, g in zip(d, gd)]
            wn = [max(0.0, wv - cur_step * g) for wv, g in zip(w, gw)]
            obj_n, gd_n, gw_n, Gn, Kn, logZn = eval_obj_grad(dn, wn)
            if obj_n <= obj - 1e-4 * (
                sum((dv - dnv) * g for dv, dnv, g in zip(d, dn, gd))
                + sum((wv - wnv) * g for wv, wnv, g in zip(w, wn, gw))
            ):
                # BB step estimate
                sd = [dnv - dv for dnv, dv in zip(dn, d)]
                sw = [wnv - wv for wnv, wv in zip(wn, w)]
                yd = [g2 - g1 for g2, g1 in zip(gd_n, gd)]
                yw = [g2 - g1 for g2, g1 in zip(gw_n, gw)]
                sy = sum(a * c for a, c in zip(sd, yd)) + sum(a * c for a, c in zip(sw, yw))
                ss = sum(a * a for a in sd) + sum(a * a for a in sw)
                if sy > 1e-18:
                    step = min(100.0, max(1e-4, ss / sy))
                else:
                    step = 1.0
                d, w, obj, gd, gw, G, K, logZ = dn, wn, obj_n, gd_n, gw_n, Gn, Kn, logZn
                break
            cur_step *= 0.5
        else:
            break

    # Active-set Newton polish on free coordinates (diagonal + active edges with w > 0)
    def solve_linear(A, rhs):
        m = len(rhs)
        M = [A[r][:] + [rhs[r]] for r in range(m)]
        for col in range(m):
            piv = max(range(col, m), key=lambda r: abs(M[r][col]))
            if abs(M[piv][col]) < 1e-15:
                return None
            M[col], M[piv] = M[piv], M[col]
            fac = M[col][col]
            for j in range(col, m + 1):
                M[col][j] /= fac
            for r in range(m):
                if r != col:
                    f = M[r][col]
                    for j in range(col, m + 1):
                        M[r][j] -= f * M[col][j]
        return [M[r][m] for r in range(m)]

    for _ in range(12):
        active = [k for k in range(len(w)) if w[k] > 1e-12 or gw[k] < -1e-12]
        m = (n - 1) + len(active)
        if m == 0:
            break
        gvec = gd + [gw[k] for k in active]
        if max(abs(x) for x in gvec) < 1e-14:
            break
        eps = 1e-7
        J = [[0.0] * m for _ in range(m)]
        for c_idx in range(m):
            dp = d[:]
            wp = w[:]
            if c_idx < n - 1:
                dp[c_idx] += eps
            else:
                wp[active[c_idx - (n - 1)]] += eps
            _, gdp, gwp, _, _, _ = eval_obj_grad(dp, wp)
            gp = gdp + [gwp[k] for k in active]
            for r_idx in range(m):
                J[r_idx][c_idx] = (gp[r_idx] - gvec[r_idx]) / eps
        delta = solve_linear(J, [-x for x in gvec])
        if delta is None:
            break
        alpha = 1.0
        cur_norm = max(abs(x) for x in gvec)
        while alpha > 1e-6:
            dn = [d[i] + alpha * delta[i] for i in range(n - 1)]
            wn = w[:]
            for idx_a, k in enumerate(active):
                wn[k] = max(0.0, w[k] + alpha * delta[(n - 1) + idx_a])
            obj_n, gd_n, gw_n, Gn, Kn, logZn = eval_obj_grad(dn, wn)
            new_norm = max(
                max((abs(x) for x in gd_n), default=0.0),
                max((abs(min(wv, g)) for wv, g in zip(wn, gw_n)), default=0.0),
            )
            if new_norm < cur_norm or obj_n < obj:
                d, w, obj, gd, gw, G, K, logZ = dn, wn, obj_n, gd_n, gw_n, Gn, Kn, logZn
                break
            alpha *= 0.5
        else:
            break

    # Normalize primal feasibility
    scales = [math.sqrt(p[i] / G[i][i]) for i in range(n)]
    Gp = [[G[i][j] * scales[i] * scales[j] for j in range(n)] for i in range(n)]
    roots = [math.sqrt(x) for x in p]
    for (i, j, _), floor in zip(edges, b):
        if Gp[i][j] < floor:
            r1 = roots[i] * roots[j]
            mix = (floor - Gp[i][j]) / (r1 - Gp[i][j])
            Gp = [[(1.0 - mix) * Gp[r][s] + mix * roots[r] * roots[s] for s in range(n)] for r in range(n)]
    lower = vn_entropy_real(Gp)
    return dict(upper=obj, lower=lower, gap=obj - lower, G=Gp, K=K)


def check_path_slack_and_graphs():
    """Verify the 3-vertex path slack example, complete/cycle closed forms, and mixed ensembles."""
    # 1. Three-vertex path P_3: p = (1/3, 1/3, 1/3), c01 = c12 = 1/sqrt(2), c02 = 0
    s2 = 1.0 / math.sqrt(2.0)
    G_exact_zero = [
        [1 / 3, s2 / 3, 0.0],
        [s2 / 3, 1 / 3, s2 / 3],
        [0.0, s2 / 3, 1 / 3],
    ]
    S_singular = vn_entropy_real(G_exact_zero)
    assert_close(S_singular, math.log(3.0) - (2 / 3) * math.log(2.0), 1e-13, "P3 singular")
    res_p3 = solve_dual_coordinate([1 / 3, 1 / 3, 1 / 3], [(0, 1, s2), (1, 2, s2)])
    assert abs(res_p3["gap"]) < 1e-11, f"P3 gap {res_p3['gap']}"
    assert res_p3["G"][0][2] > 0.1, f"Expected strict slack on non-edge (0,2): {res_p3['G'][0][2]}"
    assert_close(res_p3["G"][0][2], 0.1039397786, 1e-9, "P3 free entry")
    assert_close(res_p3["lower"], 0.7181075988, 1e-9, "P3 graph entropy")
    for i in (0, 1):
        assert_close(res_p3["G"][i][i+1], s2/3, 1e-10, "P3 tight edge")
    assert res_p3["lower"] > S_singular + 0.04
    print(f"P_3 path (c=1/sqrt(2)): forced-zero S = {S_singular:.10f}, "
          f"graph optimum S* = {res_p3['lower']:.10f} (gap {res_p3['gap']:.2e}, G*_02 = {res_p3['G'][0][2]:.10f})")

    # 2. Complete graphs K_n vs closed forms
    max_gap = abs(res_p3["gap"])
    for n in [3, 4, 5]:
        for c in [0.25, 0.7]:
            p = [1.0 / n] * n
            k_edges = [(i, j, c) for i in range(n) for j in range(i + 1, n)]
            res_k = solve_dual_coordinate(p, k_edges)
            w_closed = [(1.0 + (n - 1) * c) / n] + [(1.0 - c) / n] * (n - 1)
            S_closed = vn_entropy_eigs(w_closed)
            assert_close(res_k["lower"], S_closed, 1e-10, f"K_{n} c={c}")
            assert_close(res_k["upper"], S_closed, 1e-10, f"K_{n} upper c={c}")
            max_gap = max(max_gap, abs(res_k["gap"]))

    # 3. Random finite-dimensional mixed ensembles: check mixed-state dual bound chi <= S(G*)
    rng = random.Random(20261226)
    n_mixed = 0
    for n in [3, 4]:
        for d in [2, 3, 4]:
            for _ in range(4):
                p = [rng.uniform(0.2, 1.0) for _ in range(n)]
                sp = sum(p)
                p = [x / sp for x in p]
                # Generate n random full-rank mixed states rho_i = A_i A_i^H / Tr(A_i A_i^H)
                rhos = []
                for _i in range(n):
                    A = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _c in range(d)] for _r in range(d)]
                    norm2 = sum(abs(z) ** 2 for row in A for z in row)
                    inv = 1.0 / math.sqrt(norm2)
                    A = [[z * inv for z in row] for row in A]
                    rhos.append(mat_mul(A, mat_conj_transpose(A)))
                # Average state and Holevo chi
                rho_bar = [[sum(p[i] * rhos[i][r][s] for i in range(n)) for s in range(d)] for r in range(d)]
                chi = vn_entropy_herm(rho_bar) - sum(p[i] * vn_entropy_herm(rhos[i]) for i in range(n))
                # Compute ||sqrt(rho_i) sqrt(rho_j)||_1 by realifying each Hermitian matrix.
                sqrts = []
                for rho in rhos:
                    # Build 2d x 2d real symmetric matrix
                    R = [[0.0] * (2 * d) for _ in range(2 * d)]
                    for r in range(d):
                        for s in range(d):
                            z = rho[r][s]
                            R[r][s] = z.real
                            R[r + d][s + d] = z.real
                            R[r][s + d] = -z.imag
                            R[r + d][s] = z.imag
                    wR, UR = jacobi_eigh_real(R)
                    sw = [math.sqrt(max(0.0, x)) for x in wR]
                    SR = [[sum(UR[r][k] * sw[k] * UR[s][k] for k in range(2 * d)) for s in range(2 * d)] for r in range(2 * d)]
                    S = [[complex(SR[r][s], SR[r + d][s]) for s in range(d)] for r in range(d)]
                    sqrts.append(S)
                edges = []
                for i in range(n):
                    for j in range(i + 1, n):
                        fij = trace_norm_complex(mat_mul(sqrts[i], sqrts[j]))
                        assert 0 <= fij < 1, f"Unexpected root fidelity {fij}"
                        edges.append((i, j, fij))
                res = solve_dual_coordinate(p, edges)
                assert abs(res["gap"]) < 1e-9, f"Mixed gap {res['gap']}"
                assert chi <= res["upper"] + 1e-9, f"Bound violated: chi={chi} > upper={res['upper']}"
                max_gap = max(max_gap, abs(res["gap"]))
                n_mixed += 1
    print(f"PASS: 6 complete-graph closed forms + P_3 slack + {n_mixed} random mixed ensembles "
          f"(max absolute primal-dual gap {max_gap:.2e}).")


def main():
    check_proof_examples()
    check_jozsa_schlienz_D1_D2()
    check_capacity_increase()
    check_four_state_cycle()
    check_path_slack_and_graphs()
    print("PASS: four exact rational characteristic polynomials and purities, and all numerical checks.")


if __name__ == "__main__":
    main()
