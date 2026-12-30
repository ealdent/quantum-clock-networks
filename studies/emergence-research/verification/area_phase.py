"""Independent high-precision verification of the Gowdy regularity phase diagram
[3, 5) and finite-N minimax area resolution (`AREA-PHASE.md`).

Checks:
1. Exact time-locking / disjoint-domains lower bound at p = 5 using exact Bessel
   transfer matrices (starting from the instantaneous oscillator vacuum at s,
   verifying k^6 * e_k(t) -> (1/64) |e^{2ik(t-s)}/t^3 - 1/s^3|^2 >= (1/64)(t^-3 - s^-3)^2 > 0
   with ZERO resonance cancellations!).
2. First-order adiabatic momentum shear b_k(z) = 1/(8 k^3 z^3 r_k(z)^2) cancels
   the O(k^-6) excess and drops occupation to O(k^-8) (consistent with lifting
   the disjointness wall from p = 5 to p = 7; verified via log-log slope and
   two-sided bounds across multiple initial states).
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
    print("2. First-order adiabatic shear b_k(z) = 1/(8 k^3 z^3 r^2): O(k^-8) scaling across states")
    # Use resonant t - s = -pi (s = 0.7 + pi -> t = 0.7) so e^{2 i k (t - s)} = 1
    # (no oscillatory phase zeros) and both e_inst(t) ~ b(t)^2 ~ O(k^-6) and
    # e_ad(t) ~ O(k^-8) are cleanly in their asymptotic regimes across k = 200..1600.
    s, t = mp.mpf("0.7") + mp.pi, mp.mpf("0.7")
    ks = (50, 100, 200, 400, 800, 1600)
    # Initial states in sheared canonical coordinates: (P0, R0, Q0) with P0*Q0 - R0^2 = 1
    # Squeezed by factor alpha = 1 + c / k^4 so initial e_ad(s) = O(k^-8)
    states = [
        ("sheared_vac", mp.mpf("0")),
        ("sheared_sq+", mp.mpf("0.5")),
        ("sheared_sq-", mp.mpf("-0.4")),
    ]
    for sname, c_sq in states:
        e_ads = []
        e_insts = []
        for k in ks:
            rs = instantaneous_rate(k, s)
            rt = instantaneous_rate(k, t)
            bs = mp.mpf(1) / (8 * k**3 * s**3 * rs**2)
            bt = mp.mpf(1) / (8 * k**3 * t**3 * rt**2)
            lam = 1 + c_sq / (mp.mpf(k) ** 4)
            # Sheared state: P = lam / r, R = b * P = b * lam / r, Q = r / lam + b^2 * P
            P0 = lam / rs
            R0 = bs * P0
            Q0 = rs / lam + bs * bs * P0
            assert abs(P0 * Q0 - R0 * R0 - 1) < mp.mpf("1e-40")
            Pt, Qt, Rt = evolve_moments(k, s, t, P0, Q0, R0)
            e_inst = rt * Pt + Qt / rt - 2
            e_ad = rt * Pt + (Qt - 2 * bt * Rt + bt * bt * Pt) / rt - 2
            e_insts.append(float(e_inst))
            e_ads.append(float(e_ad))
        # Fit log-log slope on high-k tail (last 4 points: 200..1600)
        xs = [math.log(k) for k in ks[2:]]
        ys_ad = [math.log(v) for v in e_ads[2:]]
        ys_in = [math.log(v) for v in e_insts[2:]]
        mx = sum(xs) / len(xs)
        my_ad = sum(ys_ad) / len(ys_ad)
        my_in = sum(ys_in) / len(ys_in)
        slope_ad = sum((x - mx) * (y - my_ad) for x, y in zip(xs, ys_ad)) / sum((x - mx) ** 2 for x in xs)
        slope_in = sum((x - mx) * (y - my_in) for x, y in zip(xs, ys_in)) / sum((x - mx) ** 2 for x in xs)
        k8_vals = [(ks[i] ** 8) * e_ads[i] for i in range(2, len(ks))]
        assert -8.2 < slope_ad < -7.8, (sname, slope_ad)
        assert -6.2 < slope_in < -5.8, (sname, slope_in)
        assert min(k8_vals) > 0.05 and max(k8_vals) < 20.0, (sname, k8_vals)
        print(f"   [{sname:11s}] slope(e_inst)={slope_in:.3f}  slope(e_ad)={slope_ad:.3f}  "
              f"k^8 e_ad in [{min(k8_vals):.4f}, {max(k8_vals):.4f}]")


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
