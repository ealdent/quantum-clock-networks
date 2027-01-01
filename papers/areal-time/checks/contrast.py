"""Signed extrema of the early reduced Hamiltonian.

The first check uses direct matrices. The second is a numerical stress
test, not a proof. It sums low harmonics individually and integrates the
rest on a fine mesh in log mode number. Keeping lambda/v finite avoids
large factors at extremely small areas.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from baseline import f
from vacua import covariance, fundamental, gap


def matrices():
    with mp.workdps(110):
        for y in ("1e-8", ".05", "1", "4", "100"):
            x = mp.mpf(y)
            H = fundamental(x)
            H = H*H.T
            r = mp.sqrt(1+1/(4*x*x))
            I = covariance(r, mp.mpf(0))
            c = gap(H, I)
            a = x*r/2
            L = a/x*(1+c/2+mp.sqrt(c*(c+4))/2)
            for s in (-1, 1):
                for h in ("1.001", "10", "1000"):
                    mu = L*mp.mpf(h)
                    D = mp.sqrt((mu*x-s*a)**2-s*mu*x*a*c)
                    U = 2*mu*x-s*a*(2+c)
                    V = (mu*x*H-s*a*I)/D
                    assert V[0, 0] > 0 and abs(mp.det(V)-1) < mp.mpf("1e-93")
                    e = a*a*c*(c+4)/D/(U+2*D)
                    assert abs(e-gap(H, V)) < mp.mpf("1e-93")
                    objective = s*a*gap(I, V)-mu*x*gap(H, V)
                    assert abs(objective-2*(mu*x-s*a-D)) < mp.mpf("1e-86")
        print("PASS signed dual, purity and derivative in 30 matrix comparisons")


def profile():
    # Direct Bessel values at moderate products. For tiny products
    # keep the full quadratic polynomial in log x.
    z = np.linspace(-16, np.log(64), 2001)
    with mp.workdps(40):
        values = np.log([float(f(mp.exp(float(u)))) for u in z])

    def evaluate(u):
        L = np.log(2)-np.euler_gamma-u
        tiny = np.pi/8+L**2/(2*np.pi)+(1-L)/np.pi-.5
        return np.where(u < z[0], tiny, np.exp(np.interp(u, z, values)))

    assert abs(evaluate(z[0]-1e-12)/evaluate(z[0])-1) < 1e-11
    return evaluate


def cells(vlog, evaluate, start, step):
    # Integrate the long smooth middle interval in log j. The two ends
    # use a much finer grid. Store 1/j and wt/j, never j on that grid.
    y0 = np.log(start+.5)
    y1 = vlog+np.log(64.)
    j = np.arange(1., start+1)
    terms = [(np.log(j), 1/j)]
    cuts = [y0, y1] if vlog < 100 else [y0, 32, vlog-32, y1]
    for left, right in zip(cuts[:-1], cuts[1:], strict=True):
        if right-left > 50:
            nodes, weights = np.polynomial.legendre.leggauss(10 if start == 256 else 20)
            terms.append((left+(right-left)*(nodes+1)/2, weights*(right-left)/2))
        else:
            edges = np.linspace(left, right, 1+int(np.ceil((right-left)/step)))
            terms.append(((edges[1:]+edges[:-1])/2, np.diff(edges)))
    y, wt = [np.concatenate(v) for v in zip(*terms, strict=True)]
    u = y-vlog
    a = np.hypot(np.exp(u), .5)/2
    c = evaluate(u)/a
    return np.exp(-y), wt, a, c


def optimum(s, E, inv, wt, a, c):
    b = a*inv
    shape = 1+c/2+np.sqrt(c*(c+4))/2
    plus, minus = b*shape, b/shape
    edge = plus[0] if s == 1 else 0.
    assert plus[0] == np.max(plus)

    def schedule(delta):
        # j^2 e_j as a function of the distance from the pole.
        D = np.sqrt((delta+(edge-s*plus))*(delta+(edge-s*minus)))
        return a**2*c*(c+4)/D/(2*delta+(2*edge-s*b*(c+2))+2*D)

    lo, hi = 0., 2*plus[0]
    while np.sum(wt*schedule(hi)) > E:
        hi *= 2
    for _ in range(140):
        mid = (lo+hi)/2
        if mid == lo or mid == hi:
            break
        if np.sum(wt*schedule(mid)) > E:
            lo = mid
        else:
            hi = mid
    z = schedule(hi)
    assert abs(np.sum(wt*z)/E-1) < 1e-10
    gain = np.sum(wt*a*(s*(1+c/2)*z*inv+.5*np.sqrt(c*(4+c)*z*(4+z*inv**2))))
    return gain, z[0]/E


def crossover():
    evaluate = profile()
    errors = []
    for vlog in (12, 48, 192, 4096, 65536, 1.e6, 1.e9):
        coarse = cells(vlog, evaluate, 256, .025)
        fine = cells(vlog, evaluate, 512, .0125)
        for k in (.02, .05, .2):
            E = k*vlog
            rise, share = optimum(1, E, *fine)
            fall, _ = optimum(-1, E, *fine)
            for sign, gain in [(1, rise), (-1, fall)]:
                assert abs(optimum(sign, E, *coarse)[0]/gain-1) < 1.e-5
            leading = np.sqrt(E*vlog/5) if k <= .05 else E+vlog/20
            high = vlog**2/(2*np.pi)*leading
            low = np.sqrt(E)*(vlog-.5*np.log(max(1, E)))**2.5/(2*np.pi*np.sqrt(5))
            print(f"  log v={vlog:7g}  E/log v={k:g}  rise/leading={rise/high:.5f}  "
                  f"fall/leading={fall/low:.5f}  first share={share:.5f}")
            if vlog >= 192:
                assert abs(rise/high-1) < .05 and abs(fall/low-1) < .11
            if k == .05:
                errors.append(share)
            if vlog >= 4096:
                assert abs(share-max(0, 1-1/(20*k))) < .14
        if vlog >= 192:
            for offset in (-.5, 0., .5):
                E = vlog/20+offset*vlog**(1/3)
                z = optimum(1, E, *fine)[1]*E/vlog**(1/3)
                residual = z-.1/z**2-offset
                print(f"    critical offset={offset:4.1f}  first/L^(1/3)={z:.6f}  "
                      f"equation residual={residual:.6f}")
                if vlog >= 1.e6:
                    assert abs(residual)*vlog**(1/3) < 12
                if vlog == 1.e9:
                    assert abs(residual) < .012
    assert max(np.diff(errors)) < 0
    print("PASS extremal energies, concentration and critical first-mode equation")


if __name__ == "__main__":
    matrices()
    crossover()
