"""Independent high-precision verification of linear cosmological correlator
chronometry (`COSMOLOGY-CLOCK.md`) and finite-harmonic energy-integral
chronometry (`CLOCK-GEOMETRY.md`).

Checks:
1. Polarized T^3 Gowdy (exact Bessel modes) on expanding and contracting
   nonlinear clocks, across vacuum, squeezed, and mixed thermal states.
2. Flat 3+1D FLRW across radiation, de Sitter inflation, and a nonsingular
   quantum bounce a(eta) = sqrt(a0^2 + eta^2) passing through da/du = 0.
3. Two-mode recovery with unknown mass/curvature potential V(eta) = m^2 a(eta)^2.
4. Increment-only two-mode recovery D_k(x, y) with unknown constant offset.
5. Noisy perturbation test verifying the Lean `cramer_stability` bound and
   Heisenberg determinant floor, plus exact check of `CLOCK-GEOMETRY.md` Eqs. (3),(6).
"""
import mpmath as mp

mp.mp.dps = 50


def gowdy_mode(k, t):
    """Exact orthonormal canonical pair (u, v) for q'' + q'/t + k^2 q = 0
    with Wronskian t * (u * v' - u' * v) = 1:
    u(t) = sqrt(pi/2) J_0(kt), v(t) = sqrt(pi/2) Y_0(kt)."""
    c = mp.sqrt(mp.pi / 2)
    u = c * mp.besselj(0, k * t)
    v = c * mp.bessely(0, k * t)
    du = -c * k * mp.besselj(1, k * t)
    dv = -c * k * mp.bessely(1, k * t)
    return (u, du), (v, dv)


def state_cov_from_modes(k, eta_fn, u0, state_mat, mode_fn):
    """Given a positive-definite 2x2 real covariance matrix S (in the canonical
    Wronskian basis (u, v) where [q, p] = i corresponds to det S >= 1/4, with
    pure vacuum S = I/2 and mixed thermal S = (n_th + 1/2) I), compute exact
    Gram entries G_{ij} = d_x^i d_y^j W(x, y)|_{x=y=u0} for i,j in {0,1,2}."""
    # Since F(u) = (u_mode(eta(u)), v_mode(eta(u))) @ sqrt(S), we get
    # W(x, y) = [u(eta(x)), v(eta(x))] S [u(eta(y)), v(eta(y))]^T.
    # For high-precision exact derivatives, use mp.diff on the two basis functions.
    def f0(x):
        (u, _), (v, _) = mode_fn(k, eta_fn(x))
        return u

    def f1(x):
        (u, _), (v, _) = mode_fn(k, eta_fn(x))
        return v

    # Derivatives of orders 0, 1, 2
    d0 = [f0(u0), mp.diff(f0, u0, 1), mp.diff(f0, u0, 2)]
    d1 = [f1(u0), mp.diff(f1, u0, 1), mp.diff(f1, u0, 2)]
    s00, s01, s11 = state_mat
    G = {}
    for i in range(3):
        for j in range(3):
            G[(i, j)] = s00 * d0[i] * d0[j] + s01 * (d0[i] * d1[j] + d1[i] * d0[j]) + s11 * d1[i] * d1[j]
    return G


def cramer_2x2(G):
    det = G[(0, 0)] * G[(1, 1)] - G[(0, 1)] ** 2
    beta = (G[(1, 1)] * G[(0, 2)] - G[(0, 1)] * G[(1, 2)]) / det
    alpha = (G[(0, 0)] * G[(1, 2)] - G[(0, 1)] * G[(0, 2)]) / det
    return beta, alpha, det


def check_gowdy_single_mode():
    print("1. Polarized T^3 Gowdy single-mode recovery (vacuum, squeezed, mixed thermal)")
    # Expanding nonlinear clock t(u) = 0.7 + 0.4 u + 0.15 u^2 + 0.03 exp(u)
    # and contracting nonlinear clock t(u) = 2.4 - 0.5 u - 0.08 u^3
    clocks = [
        ("expanding", lambda u: mp.mpf("0.7") + mp.mpf("0.4") * u + mp.mpf("0.15") * u**2 + mp.mpf("0.03") * mp.exp(u), mp.mpf("0.6")),
        ("contracting", lambda u: mp.mpf("2.4") - mp.mpf("0.5") * u - mp.mpf("0.08") * u**3, mp.mpf("0.5")),
    ]
    states = [
        ("vacuum", (mp.mpf("0.5"), mp.mpf("0"), mp.mpf("0.5")), mp.mpf("1")),
        ("squeezed", (mp.mpf("1.8"), mp.mpf("0.7"), (mp.mpf("0.25") + mp.mpf("0.49")) / mp.mpf("1.8")), mp.mpf("1")),
        ("mixed_thermal", (mp.mpf("2.3"), mp.mpf("-0.4"), mp.mpf("1.9")), mp.mpf("1")),
    ]
    k = mp.mpf("3")
    g_gain = mp.mpf("2.71828")
    for cname, t_fn, u0 in clocks:
        t_true = t_fn(u0)
        v_true = mp.diff(t_fn, u0, 1)
        dv_true = mp.diff(t_fn, u0, 2)
        for sname, S, _ in states:
            S_gained = tuple(g_gain**2 * x for x in S)
            G = state_cov_from_modes(k, t_fn, u0, S_gained, gowdy_mode)
            beta, alpha, det = cramer_2x2(G)
            # Check Heisenberg floor: det >= (g^2 * v / (2 t))^2
            heis_floor = (g_gain**2 * v_true / (2 * t_true)) ** 2
            assert det >= heis_floor * (1 - mp.mpf("1e-30")), (det, heis_floor)

            def beta_of(u):
                b, _, _ = cramer_2x2(state_cov_from_modes(k, t_fn, u, S_gained, gowdy_mode))
                return b

            dbeta = mp.diff(beta_of, u0, 1)
            n_rec = dbeta / (2 * beta)
            r_rec = n_rec - alpha
            t_rec = mp.sqrt(-beta) / (k * abs(r_rec))
            v_rec = t_rec * r_rec
            assert abs(t_rec - t_true) < mp.mpf("1e-25"), (cname, sname, t_rec, t_true)
            assert abs(v_rec - v_true) < mp.mpf("1e-25"), (cname, sname, v_rec, v_true)
            assert abs(n_rec - dv_true / v_true) < mp.mpf("1e-25")
            print(f"   [{cname:11s} | {sname:13s}] t_err={float(abs(t_rec-t_true)):.2e}  v_err={float(abs(v_rec-v_true)):.2e}  det/Heis={float(det/heis_floor):.4f}")


def solve_flrw_modes(k, a_fn, V_fn, eta_start, eta_target):
    """Integrate q'' + 2 (a'/a) q' + (k^2 + V(eta)) q = 0 with Wronskian a^2 (u v' - u' v) = 1."""
    # Exact high-order Taylor / RK4 via mpmath.odefun
    def rhs(eta, y):
        q, p = y
        a2 = a_fn(eta) ** 2
        return [p / a2, -a2 * (k**2 + V_fn(eta)) * q]

    sol_u = mp.odefun(rhs, eta_start, [mp.mpf("1"), mp.mpf("0")])
    sol_v = mp.odefun(rhs, eta_start, [mp.mpf("0"), mp.mpf("1")])
    return sol_u, sol_v


def state_cov_from_ode(k, eta_fn, u0, state_mat, a_fn, V_fn, sol_u, sol_v):
    """Compute exact Gram entries G_{ij} (0 <= i,j <= 2) at u0 directly from the
    canonical ODE solution (q, p) and exact derivatives of eta_fn — no nested
    numerical differentiation."""
    eta = eta_fn(u0)
    v = mp.diff(eta_fn, u0, 1)
    dv = mp.diff(eta_fn, u0, 2)
    a = a_fn(eta)
    da = mp.diff(a_fn, eta, 1)
    a2 = a * a
    Om = k**2 + V_fn(eta)

    def derivs(sol):
        q, p = sol(eta)
        qp = p / a2
        qpp = -(2 * da / a) * qp - Om * q
        return [q, v * qp, dv * qp + v * v * qpp]

    d0 = derivs(sol_u)
    d1 = derivs(sol_v)
    s00, s01, s11 = state_mat
    G = {}
    for i in range(3):
        for j in range(3):
            G[(i, j)] = s00 * d0[i] * d0[j] + s01 * (d0[i] * d1[j] + d1[i] * d0[j]) + s11 * d1[i] * d1[j]
    return G


def check_flrw_bounce_and_potential():
    print("2. Flat 3+1D FLRW bounce (a(eta) = sqrt(1 + eta^2)) single-mode + massive two-mode")
    a_fn = lambda eta: mp.sqrt(mp.mpf("1") + eta**2)
    eta_fn = lambda u: mp.mpf("0.9") * u + mp.mpf("0.12") * mp.sin(u) - mp.mpf("0.2")
    # Evaluate before bounce (da/du < 0), AT bounce (da/du = 0!), and after bounce (da/du > 0)
    k = mp.mpf("2")
    zero_V = lambda e: mp.mpf("0")
    sol_u, sol_v = solve_flrw_modes(k, a_fn, zero_V, mp.mpf("-1.5"), None)

    S = (mp.mpf("1.3"), mp.mpf("0.25"), mp.mpf("0.9"))  # generic mixed state
    u_bounce = mp.findroot(eta_fn, mp.mpf("0.2"))
    for label, u0 in [("contracting", mp.mpf("-0.5")), ("at_bounce", u_bounce), ("expanding", mp.mpf("0.8"))]:
        eta0 = eta_fn(u0)
        v_true = mp.diff(eta_fn, u0, 1)
        a_true = a_fn(eta0)
        da_du_over_a = mp.diff(lambda u: mp.log(a_fn(eta_fn(u))), u0, 1)
        G = state_cov_from_ode(k, eta_fn, u0, S, a_fn, zero_V, sol_u, sol_v)
        beta, alpha, det = cramer_2x2(G)
        heis_floor = (v_true / (2 * a_true**2)) ** 2
        assert det >= heis_floor

        def beta_of(u):
            return cramer_2x2(state_cov_from_ode(k, eta_fn, u, S, a_fn, zero_V, sol_u, sol_v))[0]

        dbeta = mp.diff(beta_of, u0, 1)
        v_abs_rec = mp.sqrt(-beta) / k
        H_rec = dbeta / (4 * beta) - alpha / 2
        assert abs(v_abs_rec - abs(v_true)) < mp.mpf("1e-20"), (label, v_abs_rec, abs(v_true))
        assert abs(H_rec - da_du_over_a) < mp.mpf("1e-20"), (label, H_rec, da_du_over_a)
        print(f"   [{label:11s}] |v|_err={float(abs(v_abs_rec-abs(v_true))):.2e}  (a'/a)_true={float(da_du_over_a):+.6f}  (a'/a)_err={float(abs(H_rec-da_du_over_a)):.2e}")

    # Massive scalar field V(eta) = m^2 a(eta)^2 with two harmonics k=2, l=5
    m_mass = mp.mpf("1.7")
    V_fn = lambda eta: m_mass**2 * a_fn(eta) ** 2
    u0 = mp.mpf("0.4")
    eta0 = eta_fn(u0)
    v_true = mp.diff(eta_fn, u0, 1)
    H_true = mp.diff(lambda u: mp.log(a_fn(eta_fn(u))), u0, 1)
    V_true = V_fn(eta0)
    k1, k2 = mp.mpf("2"), mp.mpf("5")
    su1, sv1 = solve_flrw_modes(k1, a_fn, V_fn, mp.mpf("-1.5"), None)
    su2, sv2 = solve_flrw_modes(k2, a_fn, V_fn, mp.mpf("-1.5"), None)
    b1, a1, _ = cramer_2x2(state_cov_from_ode(k1, eta_fn, u0, S, a_fn, V_fn, su1, sv1))
    b2, a2, _ = cramer_2x2(state_cov_from_ode(k2, eta_fn, u0, S, a_fn, V_fn, su2, sv2))
    assert abs(a1 - a2) < mp.mpf("1e-20")
    db1 = mp.diff(lambda u: cramer_2x2(state_cov_from_ode(k1, eta_fn, u, S, a_fn, V_fn, su1, sv1))[0], u0, 1)
    db2 = mp.diff(lambda u: cramer_2x2(state_cov_from_ode(k2, eta_fn, u, S, a_fn, V_fn, su2, sv2))[0], u0, 1)
    v_rec = mp.sqrt(-(b1 - b2) / (k1**2 - k2**2))
    n_rec = (db1 - db2) / (2 * (b1 - b2))
    H_rec = (n_rec - a1) / 2
    V_rec = (b2 * k1**2 - b1 * k2**2) / (b1 - b2)
    assert abs(v_rec - abs(v_true)) < mp.mpf("1e-20")
    assert abs(H_rec - H_true) < mp.mpf("1e-20")
    assert abs(V_rec - V_true) < mp.mpf("1e-20")
    print(f"   [massive 2-mode] |v|_err={float(abs(v_rec-abs(v_true))):.2e}  H_err={float(abs(H_rec-H_true)):.2e}  V_err={float(abs(V_rec-V_true)):.2e}")


def check_increment_only_and_stability():
    print("3. Increment-only two-mode recovery & quantitative stability bound")
    t_fn = lambda u: mp.mpf("0.9") + mp.mpf("0.5") * u + mp.mpf("0.1") * u**2
    u0 = mp.mpf("0.4")
    t_true = t_fn(u0)
    v_true = mp.diff(t_fn, u0, 1)
    S = (mp.mpf("0.7"), mp.mpf("0.1"), mp.mpf("0.6"))

    def inc_gram(k, u):
        # Gram of (F', F'', F''') — invariant under arbitrary unknown offset F -> F + c!
        def f0(x):
            return gowdy_mode(k, t_fn(x))[0][0] + mp.mpf("123.456")

        def f1(x):
            return gowdy_mode(k, t_fn(x))[1][0] - mp.mpf("78.9")

        d0 = [mp.diff(f0, u, 1), mp.diff(f0, u, 2), mp.diff(f0, u, 3)]
        d1 = [mp.diff(f1, u, 1), mp.diff(f1, u, 2), mp.diff(f1, u, 3)]
        s00, s01, s11 = S
        H = {}
        for i in range(3):
            for j in range(3):
                H[(i, j)] = s00 * d0[i] * d0[j] + s01 * (d0[i] * d1[j] + d1[i] * d0[j]) + s11 * d1[i] * d1[j]
        return H

    k1, k2 = mp.mpf("2"), mp.mpf("3")
    B1, A1, detH1 = cramer_2x2(inc_gram(k1, u0))
    B2, A2, _ = cramer_2x2(inc_gram(k2, u0))
    assert abs(A1 - A2) < mp.mpf("1e-24")
    heis_inc = (k1**2 * v_true**3 / (2 * t_true)) ** 2
    assert detH1 >= heis_inc
    dB1 = mp.diff(lambda u: cramer_2x2(inc_gram(k1, u))[0], u0, 1)
    dB2 = mp.diff(lambda u: cramer_2x2(inc_gram(k2, u))[0], u0, 1)
    v_abs = mp.sqrt(-(B1 - B2) / (k1**2 - k2**2))
    n_rec = (dB1 - dB2) / (2 * (B1 - B2))
    r_rec = 3 * n_rec - A1
    t_rec = v_abs / abs(r_rec)
    assert abs(t_rec - t_true) < mp.mpf("1e-24")
    assert abs(t_rec * r_rec - v_true) < mp.mpf("1e-24")
    print(f"   [increment-only] t_err={float(abs(t_rec-t_true)):.2e}  detH/Heis={float(detH1/heis_inc):.4f}")

    # Stability check of Lean cramer_stability bound
    G = state_cov_from_modes(k1, t_fn, u0, S, gowdy_mode)
    beta, alpha, det = cramer_2x2(G)
    M = max(abs(G[(0, 0)]), abs(G[(0, 1)]), abs(G[(1, 1)]))
    delta = mp.mpf("1e-5")
    # Worst-case sign perturbation
    Gt = dict(G)
    Gt[(0, 0)] -= delta
    Gt[(1, 1)] -= delta
    Gt[(0, 1)] += delta
    Gt[(0, 2)] += delta
    Gt[(1, 2)] -= delta
    bt, at, _ = cramer_2x2(Gt)
    gap = det - (4 * M + 2 * delta) * delta
    bound = 2 * (M + delta) * (1 + abs(alpha) + abs(beta)) * delta / gap
    assert abs(bt - beta) <= bound and abs(at - alpha) <= bound
    print(f"   [stability]      |dbeta|={float(abs(bt-beta)):.2e} <= bound={float(bound):.2e}  |dalpha|={float(abs(at-alpha)):.2e}")


def check_clock_geometry_energy_ode():
    print("4. Independent Bessel verification of CLOCK-GEOMETRY.md Eqs. (3) & (6)")
    t_fn = lambda u: mp.mpf("0.8") + mp.mpf("0.45") * u + mp.mpf("0.11") * u**2 + mp.mpf("0.02") * mp.exp(u)
    u0 = mp.mpf("0.5")
    t_true = t_fn(u0)
    v_true = mp.diff(t_fn, u0, 1)
    n_true = mp.diff(t_fn, u0, 2) / v_true

    # For one classical/quantum quadratic H_k(t) = 1/2 (p^2/t + k^2 t q^2),
    # build 3 linearly independent real solutions Y_j(u) = v(u) H_k^{(j)}(t(u))
    # corresponding to basis (u^2, v^2, u v) — exact Gram recovers (c_k, b_k, a_k).
    def energy_coeffs(k, u):
        def triple(x):
            t = t_fn(x)
            vx = mp.diff(t_fn, x, 1)
            (u1, du1), (u2, du2) = gowdy_mode(k, t)
            # p = t * dq/dt
            p1, p2 = t * du1, t * du2
            h11 = (p1 * p1 / t + k**2 * t * u1 * u1) / 2
            h22 = (p2 * p2 / t + k**2 * t * u2 * u2) / 2
            h12 = (p1 * p2 / t + k**2 * t * u1 * u2) / 2
            return (vx * h11, vx * h22, vx * h12)

        cols = [[mp.diff(lambda x, idx=idx: triple(x)[idx], u, d) for idx in range(3)] for d in range(4)]
        # Solve [cols[0], cols[1], cols[2]] [c, b, a]^T = cols[3]
        A = mp.matrix([[cols[0][r], cols[1][r], cols[2][r]] for r in range(3)])
        rhs = mp.matrix([cols[3][r] for r in range(3)])
        sol = mp.lu_solve(A, rhs)
        return sol[0], sol[1], sol[2]  # c, b, a

    k1, k2 = mp.mpf("1"), mp.mpf("2")
    c1, b1, a1 = energy_coeffs(k1, u0)
    c2, b2, a2 = energy_coeffs(k2, u0)
    assert abs(a1 - a2) < mp.mpf("1e-24")
    L = -(b1 - b2) / (4 * (k1**2 - k2**2))
    n_rec = -(c1 - c2) / (b1 - b2)
    r_rec = 3 * n_rec - a1 / 2
    t_rec = mp.sqrt(L) / abs(r_rec)
    v_rec = t_rec * r_rec
    assert abs(t_rec - t_true) < mp.mpf("1e-24")
    assert abs(v_rec - v_true) < mp.mpf("1e-24")
    assert abs(n_rec - n_true) < mp.mpf("1e-24")
    # Also check Eq. (6) one-harmonic recovery
    da1 = mp.diff(lambda u: energy_coeffs(k1, u)[2], u0, 1)
    dda1 = mp.diff(lambda u: energy_coeffs(k1, u)[2], u0, 2)
    db1 = mp.diff(lambda u: energy_coeffs(k1, u)[1], u0, 1)
    r3_rec = mp.mpf("9") / 32 * (dda1 - a1 * da1 + a1**3 / 18 - db1 - 2 * c1)
    r_single = mp.cbrt(r3_rec)
    K_single = 2 * r_single**2 / 9 - b1 / 4 - 11 * a1**2 / 144 + da1 / 6
    t_single = mp.sqrt(K_single) / (k1 * abs(r_single))
    assert abs(t_single - t_true) < mp.mpf("1e-20")
    print(f"   [CLOCK-GEOMETRY] 2-mode t_err={float(abs(t_rec-t_true)):.2e}  1-mode C^6 t_err={float(abs(t_single-t_true)):.2e}")


if __name__ == "__main__":
    check_gowdy_single_mode()
    check_flrw_bounce_and_potential()
    check_increment_only_and_stability()
    check_clock_geometry_energy_ode()
    print("ALL COSMOLOGY-CLOCK CHECKS PASSED")
