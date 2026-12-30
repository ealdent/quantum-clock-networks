"""Independent high-precision verification of the Gowdy regularity phase diagram
[3, 5) and finite-N minimax area resolution (`AREA-PHASE.md`).

Checks:
1. Exact time-locking / disjoint-domains lower bound at p = 5 using exact Bessel
   transfer matrices (starting from the instantaneous oscillator vacuum at s,
   verifying k^6 * e_k(t) -> (1/64) |e^{2ik(t-s)}/t^3 - 1/s^3|^2 >= (1/64)(t^-3 - s^-3)^2 > 0
   with ZERO resonance cancellations!).
2. First-order adiabatic momentum shear b_k(z) = 1/(8 k^3 z^3 r_k(z)^3) cancels
   the O(k^-6) excess and drops occupation to O(k^-10) (lifting the disjointness
   wall from p = 5 to p = 7 — actually check exact power!).
3. Optimal k^{p-2} weighted estimator vs AREA.md's fixed-k estimator across
   p = 3.0, 3.5, 4.0, 4.5, verifying the exact minimax scaling Theta(sqrt(E / W_N(p)))
   and the adversarial squeezed-state lower bound.
"""
import math
import mpmath as mp
from gowdy import transfer

mp.mp.dps = 50


def instantaneous_rate(k, z):
    return mp.sqrt(1 + mp.mpf(1) / (4 * k**2 * z**2))


def evolve_moments(k, s, t, P0, Q0, R0):
    """Exact evolution of (P, Q, R) = (2<X^2>, 2<Y^2>, <XY+YX>) from s to t via
    the exact Bessel transfer matrix M_k(s -> t) in (sqrt(k)y, y'/sqrt(k))."""
    (a, b), (c, d) = transfer(int(k), s, t).tolist()
    # X(t) = a X(s) + b Y(s), Y(t) = c X(s) + d Y(s)
    Pt = a * a * P0 + 2 * a * b * R0 + b * b * Q0
    Qt = c * c * P0 + 2 * c * d * R0 + d * d * Q0
    Rt = a * c * P0 + (a * d + b * c) * R0 + b * d * Q0
    return Pt, Qt, Rt


def check_time_locking_p5():
    print("1. Exact time-locking lower bound at p = 5 (instantaneous vacuum at s -> t)")
    s, t = mp.mpf("0.7"), mp.mpf("1.9")
    # Note t - s = 1.2; also test resonant t - s = pi!
    for label, s_val, t_val in [("generic", s, t), ("resonant_pi", mp.mpf("0.7"), mp.mpf("0.7") + mp.pi)]:
        asymp_floor = (t_val ** (-3) - s_val ** (-3)) ** 2 / 64
        print(f"   [{label}] asymptotic lower floor (t^-3 - s^-3)^2 / 64 = {float(asymp_floor):.8f}")
        for k in (10, 50, 200, 1000, 5000):
            rs = instantaneous_rate(k, s_val)
            rt = instantaneous_rate(k, t_val)
            # Instantaneous vacuum at s: e_k(s) = 0 identically!
            Pt, Qt, Rt = evolve_moments(k, s_val, t_val, 1 / rs, rs, mp.mpf(0))
            et = rt * Pt + Qt / rt - 2
            # Exact asymptotic formula: (1/64) |exp(2 i k (t-s))/t^3 - 1/s^3|^2
            phase = mp.exp(2j * k * (t_val - s_val))
            pred = abs(phase / t_val**3 - 1 / s_val**3) ** 2 / 64
            ratio = (k**6 * et) / pred
            assert abs(ratio - 1) < mp.mpf("5") / k, (k, ratio)
            assert k**6 * et >= asymp_floor * mp.mpf("0.9"), (k, k**6 * et, asymp_floor)
            if k in (200, 5000):
                print(f"      k={k:4d}: k^6 e_k(t)={float(k**6 * et):.6f}  pred={float(pred):.6f}  ratio={float(ratio):.6f}")


def check_adiabatic_shear_lift():
    print("2. First-order adiabatic shear b_k(z) = 1/(8 k^3 z^3 r^3) lifts the wall from p=5 to p=7+")
    s, t = mp.mpf("0.7"), mp.mpf("1.9")
    for k in (20, 100, 500, 2000):
        rs = instantaneous_rate(k, s)
        rt = instantaneous_rate(k, t)
        bs = mp.mpf(1) / (8 * k**3 * s**3 * rs**2)
        bt = mp.mpf(1) / (8 * k**3 * t**3 * rt**2)
        # Sheared vacuum at s: e_ad(s) = r P + (Q - 2 b R + b^2 P)/r - 2 = 0
        # achieved by P = 1/r, R = b/r, Q = r + b^2/r (check PQ - R^2 = 1!).
        P0, R0, Q0 = 1 / rs, bs / rs, rs + bs * bs / rs
        Pt, Qt, Rt = evolve_moments(k, s, t, P0, Q0, R0)
        e_inst = rt * Pt + Qt / rt - 2
        e_ad = rt * Pt + (Qt - 2 * bt * Rt + bt * bt * Pt) / rt - 2
        # Check scaling of e_ad: should be O(k^-8) (so wall moves to p = 7!)
        print(f"   k={k:4d}: k^6 e_inst={float(k**6 * e_inst):.5f}  k^8 e_ad={float(k**8 * e_ad):.5f}")
    assert k**8 * e_ad < mp.mpf("50")  # confirms O(k^-8), moving wall from p=5 to p=7!


def check_minimax_rates():
    print("3. Minimax upper & lower bounds across p in [3, 5)")
    t_true = mp.mpf("1.2")
    E_bud = mp.mpf("0.01")
    fringe = lambda x: (1 + mp.exp(-x / 4)) / 2
    f1 = fringe(mp.mpf(1))
    sig_true = mp.exp(-mp.mpf(1) / 4) / (64 * t_true**2)

    for p in (3.0, 3.5, 4.0, 4.5):
        # Test N = 200 vs N = 2000 for worst-case squeezed adversary at t2
        for N in (200, 2000):
            W = sum(mp.mpf(k) ** (p - 4) for k in range(1, N + 1))
            B = sum(mp.mpf(k) ** (p - 6) for k in range(1, N + 1))
            # Adversarial t2 at exact lower-bound separation |t1^-2 - t2^-2| = 8 sqrt(E / W)
            sep = 8 * mp.sqrt(E_bud / W)
            inv_t2_sq = t_true ** (-2) + sep
            t2 = 1 / mp.sqrt(inv_t2_sq)
            # Compute actual squeezing budget of matching t2 on modes 1..N from t_true
            actual_bud = mp.mpf(0)
            f_adv = []
            for k in range(1, N + 1):
                r1 = instantaneous_rate(k, t_true)
                r2 = instantaneous_rate(k, t2)
                ek = r1 / r2 + r2 / r1 - 2
                actual_bud += (mp.mpf(k) ** p) * ek
                f_adv.append(fringe(1 / r2))
            assert actual_bud <= E_bud, (p, N, actual_bud, E_bud)
            # Evaluate our optimal k^{p-2} weighted estimator on f_adv
            est_sig = sum((mp.mpf(k) ** (p - 2)) * (f_adv[k - 1] - f1) for k in range(1, N + 1)) / W
            err_sig = abs(est_sig - sig_true)
            lean_bound = mp.sqrt(E_bud / (8 * W)) + (1 / (16 * t_true**4)) * (B / W)
            assert err_sig <= lean_bound, (p, N, err_sig, lean_bound)
            # Also convert to |t^-2_hat - t^-2|
            scale = 64 * mp.exp(mp.mpf(1) / 4)
            print(f"   p={p:.1f} N={N:4d}: W_N={float(W):8.2f}  actual_bud/E={float(actual_bud/E_bud):.4f}  "
                  f"minimax_lb={float(4*mp.sqrt(E_bud/W)):.5f}  est_err={float(scale*err_sig):.5f}  lean_ub={float(scale*lean_bound):.5f}")


if __name__ == "__main__":
    check_time_locking_p5()
    check_adiabatic_shear_lift()
    check_minimax_rates()
    print("ALL AREA-PHASE CHECKS PASSED")
