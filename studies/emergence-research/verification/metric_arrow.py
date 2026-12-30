"""Independent high-precision verification of the quantum metric-increment
commutator arrow, general separated Hilbert-transform kernel, and topological
pi-echo chronometry (`METRIC-ARROW.md`).

Uses the exact Bessel endpoint primitive from `metric.py` (no high-frequency
approximation in the propagation) to verify:
1. Universal adjacent quantum commutator ratio:
     Im<X_1, X_2> / Var(X_1) -> sign(d) * (2 log 2) / pi,
     Re<X_1, X_2> / Var(X_1) -> 0  (exact -d^2/2 real cancellation!).
2. General disjoint-interval Hilbert-transform causal kernel for r = 1, 2, 3, 5:
     Im<X(0,d), X(r*d,(r+1)*d)> / Var(X(0,d))
       -> sign(d) * ((r+1)log(r+1) + (r-1)log(r-1) - 2 r log r) / pi,
     Re -> 0!
3. Gain-free, spectrometer-free topological pi-echo area recovery:
     rho_1 = <X(t,t+d), X(t+pi,t+pi+d)> / Var(X(t,t+d)) -> t / (t + pi),
     t_hat = pi * rho_1 / (1 - rho_1) -> t,
     and backward echo (t > pi) rho_{-1} -> t / (t - pi) > 1!
4. Non-echo vanishing across generic shifts tau not in pi*Z.
"""
from math import log, pi
import numpy as np
from metric import carrier, primitive


def hilbert_kernel(r):
    if r == 1:
        return 2 * log(2) / pi
    return ((r + 1) * log(r + 1) + (r - 1) * log(r - 1) - 2 * r * log(r)) / pi


def run_kernel_check(s, t, d, high, shifts_r=(1, 2, 3, 5)):
    total = 0.0
    corrs = {r: 0j for r in shifts_r}
    echo_fwd = 0j
    echo_bwd = 0j
    non_echo = 0j
    chunk = 65_536
    for first in range(0, high, chunk):
        k = np.arange(first + 1, min(first + chunk, high) + 1, dtype=float)
        start = carrier(k * s)

        def step(a):
            return primitive(k, s, a + d, start) - primitive(k, s, a, start)

        s0 = step(t)
        s0c = s0.conj()
        total += (abs(s0) ** 2).sum()
        for r in shifts_r:
            corrs[r] += (s0c * step(t + r * d)).sum()
        echo_fwd += (s0c * step(t + pi)).sum()
        if t > pi + abs(d):
            echo_bwd += (s0c * step(t - pi)).sum()
        non_echo += (s0c * step(t + 1.23)).sum()
    return total, {r: corrs[r] / total for r in shifts_r}, echo_fwd / total, (echo_bwd / total if t > pi + abs(d) else None), non_echo / total


def main():
    print("1. Universal Hilbert-transform quantum commutator kernel (real part -> 0, imag -> sign * K(r))")
    for s, t, sign in [(1.125, 0.5, +1), (0.75, 4.2, -1)]:
        d = sign * 2.0 ** (-13)
        high = 2 ** 19  # 524,288 modes
        total, corrs, rho_fwd, rho_bwd, non_e = run_kernel_check(s, t, d, high)
        print(f"   s={s}, t={t}, sign={sign:+d}, d={d:.2e}, N={high}:")
        for r, val in corrs.items():
            target = sign * hilbert_kernel(r)
            err_re = abs(val.real)
            err_im = abs(val.imag - target)
            assert err_re < 0.01, (r, val)
            assert err_im < 0.01, (r, val, target)
            print(f"      r={r}: Re={val.real:+.6f} (target 0), Im={val.imag:+.6f} (target {target:+.6f}, err={err_im:.5f})")
        # Gain-free echo recovery of t!
        t_rec = pi * rho_fwd.real / (1.0 - rho_fwd.real)
        assert abs(t_rec - t) / t < 0.01, (t_rec, t)
        assert abs(non_e) < 0.005, non_e
        print(f"      fwd echo rho_+1 = {rho_fwd.real:.6f} (target {t/(t+pi):.6f}) -> t_rec = {t_rec:.5f} (true {t:.5f})")
        if rho_bwd is not None:
            t_rec_bwd = pi * rho_bwd.real / (rho_bwd.real - 1.0)
            assert rho_bwd.real > 1.0 and abs(t_rec_bwd - t) / t < 0.01, (rho_bwd, t_rec_bwd, t)
            print(f"      bwd echo rho_-1 = {rho_bwd.real:.6f} > 1 (target {t/(t-pi):.6f}) -> t_rec = {t_rec_bwd:.5f}")
        print(f"      non-echo (tau=1.23): |ratio| = {abs(non_e):.6f}")
    print("ALL METRIC-ARROW CHECKS PASSED")


if __name__ == "__main__":
    main()
