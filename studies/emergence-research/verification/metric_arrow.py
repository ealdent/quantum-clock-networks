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


def check_echo_coherence_diagnostic():
    """Verify C1 operational diagnostic: for a second interval [t+pi+shift, t+pi+shift+c*d],
    Cauchy-Schwarz coherence |C|/sqrt(V1*V2) -> 1 iff equal area width (c=1) AND aligned
    start (shift=0 mod pi). Also test non-echo vanishing for tau > pi (tau=4.37 not in pi*Z)."""
    print("2. Echo self-matching coherence |C|/sqrt(V1*V2) & general tau not in pi*Z vanishing")
    s, t, d = 1.125, 1.375, 2.0 ** (-12)
    high = 2 ** 18
    cases = [
        ("matched (c=1.0, shift=0)", 1.0, 0.0),
        ("unequal (c=0.8, shift=0)", 0.8, 0.0),
        ("unequal (c=0.5, shift=0)", 0.5, 0.0),
        ("shifted (c=1.0, shift=d/4)", 1.0, 0.25 * d),
    ]
    v1 = 0.0
    v2 = {name: 0.0 for name, _, _ in cases}
    corr = {name: 0j for name, _, _ in cases}
    far_nonecho = 0j
    chunk = 65_536
    for first in range(0, high, chunk):
        k = np.arange(first + 1, min(first + chunk, high) + 1, dtype=float)
        start = carrier(k * s)
        s1 = primitive(k, s, t + d, start) - primitive(k, s, t, start)
        s1c = s1.conj()
        v1 += (abs(s1) ** 2).sum()
        for name, c_w, shift in cases:
            a2 = t + pi + shift
            s2 = primitive(k, s, a2 + c_w * d, start) - primitive(k, s, a2, start)
            v2[name] += (abs(s2) ** 2).sum()
            corr[name] += (s1c * s2).sum()
        s_far = primitive(k, s, t + 4.37 + d, start) - primitive(k, s, t + 4.37, start)
        far_nonecho += (s1c * s_far).sum()
    for name, c_w, shift in cases:
        coh = abs(corr[name]) / np.sqrt(v1 * v2[name])
        rho = (corr[name] / v1).real
        t_rec = pi * rho / (1.0 - rho)
        print(f"   [{name:28s}] |C|/sqrt(V1*V2)={coh:.5f}  rho={rho:.5f}  t_naive={t_rec:.4f}")
        if c_w == 1.0 and shift == 0.0:
            assert coh > 0.995 and abs(t_rec - t) < 0.01
        else:
            assert coh < 0.95
    assert abs(far_nonecho / v1) < 0.005
    print(f"   [far non-echo tau=4.37 > pi  ] |ratio|={abs(far_nonecho / v1):.6f}")


def check_phased_frozen_envelope():
    """Verify M3 (`perturbed_ratio_limit_phased`): factoring out the common per-mode
    unit base phase c_k = e^{2 i k (t - s)} makes
    sup_k k * |e_k - c_k * shiftedAmp(t,0,d,k)| / |d| stay O(1) as d -> 0."""
    print("3. Per-mode phase-factored GowdyFrozen error envelope (`perturbed_ratio_limit_phased`)")
    s, t = 1.125, 0.5
    k = np.arange(1, 65_537, dtype=float)
    start = carrier(k * s)
    # Exact unit base phase c_k = exp(2 i k (t - s)) (|c_k| = 1)
    ck = np.exp(2j * k * (t - s))
    for exp_p in (8, 11, 14):
        d = 2.0 ** (-exp_p)
        ek = primitive(k, s, t + d, start) - primitive(k, s, t, start)
        uk = (1.0 - np.exp(2j * k * d)) / (8.0 * k * t)
        c_phased = np.max(k * abs(ek - ck * uk) / abs(d))
        c_unphased = np.max(k * abs(ek - uk) / abs(d))
        print(f"   d=2^-{exp_p:2d}: sup k|e_k - c_k u_k|/|d| = {c_phased:.4f}  (unphased = {c_unphased:.1f})")
        assert c_phased < 2.0, (exp_p, c_phased)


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
        # Gain-free echo recovery of t (equal-width aligned intervals)!
        t_rec = pi * rho_fwd.real / (1.0 - rho_fwd.real)
        assert abs(t_rec - t) / t < 0.01, (t_rec, t)
        assert abs(non_e) < 0.005, non_e
        print(f"      fwd echo rho_+1 = {rho_fwd.real:.6f} (target {t/(t+pi):.6f}) -> t_rec = {t_rec:.5f} (true {t:.5f})")
        if rho_bwd is not None:
            t_rec_bwd = pi * rho_bwd.real / (rho_bwd.real - 1.0)
            assert rho_bwd.real > 1.0 and abs(t_rec_bwd - t) / t < 0.01, (rho_bwd, t_rec_bwd, t)
            print(f"      bwd echo rho_-1 = {rho_bwd.real:.6f} > 1 (target {t/(t-pi):.6f}) -> t_rec = {t_rec_bwd:.5f}")
        print(f"      non-echo (tau=1.23): |ratio| = {abs(non_e):.6f}")
    check_echo_coherence_diagnostic()
    check_phased_frozen_envelope()
    print("ALL METRIC-ARROW CHECKS PASSED")


if __name__ == "__main__":
    main()
