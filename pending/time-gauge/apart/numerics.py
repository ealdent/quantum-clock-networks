#!/usr/bin/env python3
"""Floating-point tables for the test that separates entanglement from the dilaton.

The diamond is fixed at proper width w = 4 L unless a line says otherwise, and
only the state changes. A state is the lowest state of the strip, relabelled
by a map F of the circle (which squeezes it) and then given a wave d (which
shifts every observable by a number).

- Its energy density above the lowest state is e_F + d^2 / 2, with
  e_F = (1/2 - F'^2 / 2 - {F, theta}) / 12.
- The state of the two rays is the lowest state's on the image of the rays
  under F, whatever d is. For the maps used here the image is the pair of
  rays of a diamond of another width w'.

The mutual information comes from the closed expression and the negativity
from the mode calculation, both in ../field/numerics.py. Nothing here is exact.
"""
import importlib.util
import math
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "field_numerics", Path(__file__).resolve().parent.parent / "field" / "numerics.py")
field = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(field)

WIDTH = 4.0
SIGMA = math.asin(math.tanh(WIDTH / 2))       # half the angle of a ray on the circle
AMP = 1.0


def excess(f1, f2, f3):
    return (0.5 - 0.5 * f1 * f1 - (f3 / f1 - 1.5 * (f2 / f1) ** 2)) / 12


def tuned(p):
    b = (p - 1) * (p * p + p - 8) / 96
    return (p - 1) / 2 - 2 * b, b


def wiggle(p):
    a, b = tuned(p)

    def jets(th):
        return (th + a * math.sin(2 * th) + b * math.sin(4 * th),
                1 + 2 * a * math.cos(2 * th) + 4 * b * math.cos(4 * th),
                -4 * a * math.sin(2 * th) - 16 * b * math.sin(4 * th),
                -8 * a * math.cos(2 * th) - 64 * b * math.cos(4 * th))
    return jets


def dilation(lam):
    def jets(th):
        t = math.tan(th)
        den = 1 + lam * lam * t * t
        return (math.atan2(lam * math.sin(th), math.cos(th)),
                lam * (1 + t * t) / den,
                2 * lam * (1 - lam * lam) * t * (1 + t * t) / den ** 2,
                2 * lam * (1 - lam * lam) * (1 + t * t)
                * ((1 + 3 * t * t) * den - 4 * lam * lam * t * t * (1 + t * t)) / den ** 3)
    return jets


def split(jets, th, h):
    """Half the two-point function of the relabelled state minus the lowest state's."""
    (fx, dx, _, _), (fy, dy, _, _) = jets(th - h / 2), jets(th + h / 2)
    return -0.5 * (dx * dy / (4 * math.sin((fx - fy) / 2) ** 2) - 1 / (4 * math.sin(h / 2) ** 2))


def simpson(fn, lo, hi, n=2000):
    h = (hi - lo) / n
    return h / 3 * (fn(lo) + fn(hi) + sum((4 if k % 2 else 2) * fn(lo + k * h) for k in range(1, n)))


def width_of(sigma):
    return 2 * math.atanh(math.sin(sigma))


def both(sigma):
    """Mutual information and negativity of the two rays of half angle sigma."""
    y = math.cos(sigma) ** 2
    coarse, fine = field.rays(48, y), field.rays(64, y)
    return field.info(y), field.limit(coarse[1], fine[1], 48, 64)


def main():
    print("A. the energy of a relabelled state against direct point splitting")
    worst = 0.0
    for jets in [wiggle(p) for p in (0.8, 0.9, 1.1, 1.2, 1.3)] + [dilation(l) for l in (0.5, 0.8, 1.25, 2.0)]:
        for th in (0.0, 0.3, 0.9, 1.3, 2.0, 2.9):
            fine = (4 * split(jets, th, 5e-3) - split(jets, th, 1e-2)) / 3
            worst = max(worst, abs(fine - excess(*jets(th)[1:])))
    assert worst < 1e-8
    print(f"   nine relabellings at six angles: worst difference {worst:.1e}")

    base_i, base_e = both(SIGMA)
    print(f"B. a wave d = A sin(theta) on the lowest state, diamond of width {WIDTH:g} L")
    print("   A      I          E_N        gain minus corner slope   dilaton at the middle")
    top = math.tan(SIGMA)                      # affine length of a ray over L, exp of the reading

    def stress(q, amp):
        u = q * top
        th = 2 * math.atan(u) - SIGMA
        return top * top * 0.5 * (amp * math.sin(th)) ** 2 * (2 / (1 + u * u)) ** 2

    last = -1.0
    for amp in (0.0, 0.5, 1.0, 2.0):
        slope = simpson(lambda q: q * stress(q, amp), 0, 1)
        angle = 0.5 * amp * amp * simpson(lambda th: math.sin(th + SIGMA) * math.sin(th) ** 2, -SIGMA, SIGMA)
        assert abs(slope - angle) < 1e-9
        mid = simpson(lambda x: (min(0.5, x) - 0.5 * x) * stress(x, amp), 0, 0.5) + simpson(
            lambda x: (min(0.5, x) - 0.5 * x) * stress(x, amp), 0.5, 1)
        assert slope > last and (amp == 0 or mid > 0)
        last = slope
        print(f"   {amp:<5g}  {base_i:.6f}   {base_e:.6f}   {slope:<24.6f}  {mid:.6f}")
    print("   the entanglement columns do not depend on A: the wave shifts means and nothing else")

    print(f"C. states with the same energy A^2 sin^2(theta) / 2 at every angle, A = {AMP:g}, width {WIDTH:g} L")
    print("   p      width whose rays match   I          E_N        least A^2 - 2e/sin^2   charge     energy mismatch")
    grid = [k * math.pi / 4000 for k in range(1, 4000)]
    rows = []
    for p in (0.8, 0.9, 1.0, 1.1, 1.2, 1.3):
        jets = wiggle(p)
        gaps = [AMP * AMP - 2 * excess(*jets(th)[1:]) / math.sin(th) ** 2 for th in grid]
        assert min(gaps) > 0.2 and min(jets(th)[1] for th in grid) > 0.5
        wave = lambda th: math.sin(th) * math.sqrt(AMP * AMP - 2 * excess(*jets(th)[1:]) / math.sin(th) ** 2)
        ring = [(k + 0.5) * 2 * math.pi / 4000 for k in range(4000)]
        charge = sum(wave(th) for th in ring) * 2 * math.pi / 4000
        miss = max(abs(excess(*jets(th)[1:]) + wave(th) ** 2 / 2 - AMP * AMP * math.sin(th) ** 2 / 2)
                   for th in ring)
        assert abs(charge) < 1e-12 and miss < 1e-15
        assert abs(excess(*jets(0.0)[1:])) < 1e-15
        moved = jets(SIGMA)[0]
        info, neg = both(moved)
        rows.append((width_of(moved), info, neg))
        print(f"   {p:<5g}  {width_of(moved):<23.4f}  {info:.6f}   {neg:.6f}   {min(gaps):<21.4f}  "
              f"{charge:+.0e}     {miss:.0e}")
    assert all(x[0] < y[0] and x[1] < y[1] and x[2] < y[2] for x, y in zip(rows, rows[1:]))
    assert abs(rows[2][0] - WIDTH) < 1e-12
    print(f"   the same dilaton source, and I from {rows[0][1]:.4f} to {rows[-1][1]:.4f}, "
          f"E_N from {rows[0][2]:.4f} to {rows[-1][2]:.4f}")

    print("D. one of those states (p = 1.3) on diamonds of several widths")
    print("   width    reading    width whose rays match    reading it matches   I lowest state   I this state")
    jets = wiggle(1.3)
    prev, shifts = None, []
    for w in (1, 2, 4, 6, 8):
        sig = math.asin(math.tanh(w / 2))
        moved = jets(sig)[0]
        s, s2 = math.log(math.tan(sig)), math.log(math.tan(moved))
        assert prev is None or moved > prev
        prev = moved
        shifts.append(s2 - s)
        print(f"   {w:<7d}  {s:+.4f}    {width_of(moved):<24.4f}  {s2:+.4f}              "
              f"{field.info(math.cos(sig) ** 2):.6f}         {field.info(math.cos(moved) ** 2):.6f}")
    assert max(shifts) - min(shifts) > 0.1
    print(f"   the order of the readings is kept; the offset runs from {min(shifts):.3f} to {max(shifts):.3f}")

    print(f"E. the relabelling tan F = lam tan(theta), diamond of width {WIDTH:g} L")
    print("   lam    offset of the reading   width whose rays match   I          E_N        energy between")
    for lam in (0.5, 0.8, 1.25, 2.0):
        jets = dilation(lam)
        for w in (1, 3, 7):
            sig = math.asin(math.tanh(w / 2))
            assert abs(math.log(math.tan(jets(sig)[0])) - math.log(math.tan(sig)) - math.log(lam)) < 1e-12
        moved = jets(SIGMA)[0]
        info, neg = both(moved)
        es = [excess(*jets(th)[1:]) for th in grid if abs(math.cos(th)) > 1e-3]
        assert abs(min(es) - (min(lam, 1 / lam) ** 2 - 1) / 8) < 1e-4
        assert abs(max(es) - (max(lam, 1 / lam) ** 2 - 1) / 8) < 1e-4
        print(f"   {lam:<5g}  {math.log(lam):+.4f}                 {width_of(moved):<23.4f}  {info:.6f}   "
              f"{neg:.6f}   {min(es):+.4f} and {max(es):+.4f}")
    print("   the offset is log(lam) on every diamond")
    print("PASS")


if __name__ == "__main__":
    main()
