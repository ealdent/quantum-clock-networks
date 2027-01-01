"""A normalized clock window. All data are synthetic.

Solve the scalar dual by its mass equation. Independently integrate the
realizing profiles and compare the point values with other admissible
paths, including paths whose lowest mode has an internal zero.
"""
from __future__ import annotations

from typing import NamedTuple

import mpmath as mp
import numpy as np

R = mp.mpf


def threshold(s):
    return mp.pi**2*s*(2-s)/(1-s)**2


def wave(c, x):
    if c == 0:
        return x
    k = mp.sqrt(abs(c))
    return (mp.sin if c > 0 else mp.sinh)(k*x)/k


def velocity(c, x):
    if c == 0:
        return mp.mpf(1)
    return (mp.cos if c > 0 else mp.cosh)(mp.sqrt(abs(c))*x)


def price_mass(s, c):
    a, m = R(0), R(0)
    for t in (s, 1-s):
        w = wave(c, t)
        edge = velocity(c, t)/w
        a += edge
        m += t/3 if c == 0 else (t/w**2-edge)/(2*c)
    return a, m


class Pair(NamedTuple):
    share: mp.mpf
    alpha: mp.mpf
    beta: mp.mpf
    odds: mp.mpf
    mass: mp.mpf
    position: mp.mpf


def dual(s, e, d, steps=162):
    """Return the extremum for 0<d<(1-e)d_s. No mass needs rescaling at input."""
    s, e, d = map(R, (s, e, d))
    ds = threshold(s)
    g = (1-e)*ds-d
    assert 0 < s <= R(".5") and 0 < e < 1 and 0 < d and 0 < g
    lo, hi = R(0), g/e
    for _ in range(steps):
        z = (lo+hi)/2
        alpha = mp.pi**2+(d+e*z)/(1-e)
        beta = mp.pi**2-z
        pa, ma = price_mass(s, alpha)
        pb, mb = price_mass(s, beta)
        assert ma > 0 and mb > 0 and pa < 0 < pb
        odds = pb/(-pa)
        # Derivative of the quotient has the sign of this difference.
        if (1-e)*mb > e*odds*ma:
            lo = z
        else:
            hi = z
    return Pair(1/(1+odds), alpha, beta, odds, odds*ma+mb, e*(mp.pi**2+d-beta)/((1-e)*(ds-d)))


def probability(s, e, d):
    if e >= 1 or d >= (1-e)*threshold(s):
        return R(1)
    if d == 0:
        return e
    return dual(s, e, d).share


def integrated(s, c):
    # Direct quadrature, independent of the derivative formula used by dual().
    def norm(fun):
        return sum(mp.quad(lambda r: (fun(c, r)/wave(c, t))**2, [0, t])
                   for t in (s, 1-s))
    return norm(wave), norm(velocity)


def close(x, y, tol="1e-28"):
    assert abs(x-y) <= R(tol)*(1+abs(y)), (x, y)


def check_integrals():
    for s, e, fraction in [(".1", ".08", ".23"), (".25", ".32", ".8"),
                            (".02", ".4", ".99"), (".125", ".00001", ".46")]:
        s, e, fraction = map(R, (s, e, fraction))
        d = threshold(s)*(1-e)*fraction
        p = dual(s, e, d)
        ma, ka = integrated(s, p.alpha)
        mb, kb = integrated(s, p.beta)
        close(p.odds*ma+mb, p.mass)
        close(mb/p.mass, e)
        close((p.odds*ka+kb)/p.mass, mp.pi**2+d)
        close(price_mass(s, p.alpha)[0]*p.odds + price_mass(s, p.beta)[0], 0)
        for y in [s+(R(".5")-s)*j/6 for j in range(7)]:
            pa = price_mass(y, p.alpha)[0]
            pb = price_mass(y, p.beta)[0]
            assert pb/-pa >= p.odds*(1-R("1e-38"))
        for pos in range(1, 50):
            z = ((1-e)*threshold(s)-d)/e*pos/50
            pa = price_mass(s, mp.pi**2+(d+e*z)/(1-e))[0]
            pb = price_mass(s, mp.pi**2-z)[0]
            assert pb/-pa <= p.odds*(1+R("1e-38"))
    for c in [0, 5, -5]:
        m, k = integrated(R(".27"), R(c))
        a, b = price_mass(R(".27"), R(c))
        close(m, b)
        close(k-c*m, a)
    # The zero on the long side has derivative jumps but is continuous.
    s, e = R(".1"), R(".00001")
    for t, mass in [(1, e), (1-s, 1-e)]:
        amp = mp.sqrt(2*mass/t)
        close(mp.quad(lambda x: (amp*mp.sin(mp.pi*x/t))**2, [0, t]), mass)
        close(mp.quad(lambda x: (amp*mp.pi/t*mp.cos(mp.pi*x/t))**2,
                      [0, t]), mass*(mp.pi/t)**2)
    assert probability(s, e, (1-e)*threshold(s)) == 1


def check_paths():
    # Random normalized two-channel finite sine series. The energies of
    # all the series are evaluated exactly in the basis up to rounding.
    random = np.random.default_rng(10359)
    n = np.arange(1., 13.)
    n2 = (n**2-1.)*np.pi**2
    for s, e, ratio in [(".07", ".004", ".81"), (".16", ".08", ".2"),
                        (".24", ".3", ".7")]:
        s, e, ratio = map(R, (s, e, ratio))
        d = ratio*(1-e)*threshold(s)
        p = dual(s, e, d)
        u = np.linspace(float(s), 1.-float(s), 61)
        sin = np.sqrt(2.)*np.sin(np.pi*n[:, None]*u)
        c = random.normal(size=(2048, 2, n.size))/n**1.8
        c[:, :, 0] = 0.
        share = random.uniform(.2, 1., len(c))*float(e)
        masses = np.stack([1.-share, share], axis=1)
        split = random.random(len(c))
        extra = float(d)*np.stack([1.-split, split], axis=1)
        c *= np.sqrt(np.minimum(extra/((c**2)@n2), .99*masses/np.sum(c**2, axis=2)))[:, :, None]
        c[:, :, 0] = np.sqrt(masses-np.sum(c**2, axis=2))
        assert np.max(np.sum((c**2)@n2, axis=1)) <= float(d)*(1+1.e-12)
        vals = (c@sin)**2
        assert np.max(vals[:, 1, :]/np.sum(vals, axis=1)) <= float(p.share)+1.e-11


def order(s, e, d):
    if 2*d <= threshold(s):
        return min(1, e+min(d/s, mp.sqrt(e*d)/s**2))
    if d >= threshold(s):
        return R(1)
    return min(1, mp.sqrt(e/(threshold(s)-d)**3))


def check_limits():
    ratios = []
    for s in map(R, (".25", ".1", ".003", "1e-5")):
        for e in map(R, (".05", ".0001", "1e-10", "1e-20")):
            for r in map(R, ("0", "1e-7", ".1", ".5", ".75", ".999", ".999999", "1")):
                d = threshold(s)*r
                ratios.append(probability(s, e, d)/order(s, e, d))
    assert min(ratios) > .0001 and max(ratios) < 200
    print("probability / order across grid", float(min(ratios)), float(max(ratios)))
    s = R(".1")
    ds = threshold(s)
    slope = 2*mp.pi**2/(1-s)**3
    for chi in map(R, (".0001", ".01", "1")):
        delta = R("1e-9")
        p = dual(s, chi*delta**3, ds-delta)
        close(p.position, R(1)/3, "1e-7")
        limit = 1/(1+4/(3*mp.sqrt(3)*slope*mp.sqrt(chi)))
        close(p.share, limit, "1e-7")
        print("e/(d_s-d)^3, computed, limit", float(chi), float(p.share), float(limit))
    e = R("1e-6")
    print("s, e, d_s, d/d_s, worst conditional fraction")
    for r in map(R, ("0", ".25", ".5", ".9", ".99", ".999", ".999999")):
        print(*(mp.nstr(x, 10) for x in (s, e, ds, r, probability(s, e, ds*r))))


if __name__ == "__main__":
    with mp.workdps(66):
        check_integrals()
        check_paths()
        check_limits()
    print("PASS normalized window, branch probability and node transition")
