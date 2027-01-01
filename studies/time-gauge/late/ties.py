#!/usr/bin/env python3
"""Waves that share one clock: which waves are tied at which order, checked without Lean.

Three free waves with different wave numbers do not act on each other directly. The program takes the whole constraint for the size and the three
waves, and expands it in kappa. Every order is a polynomial in the three amplitudes. It checks Ties.lean: the order n ties at
most n + 1 waves. It also shows that this limit is reached, and that in the first order each pair is tied as if there were no third wave.
Then it adds up the ties of all pairs. Standard library only.
"""
import math
import random

random.seed(11)
TOP = 2


def add(*fs):
    out = {}
    for f in fs:
        for k, a in f.items(): out[k] = out.get(k, 0) + a
    return out


def scale(c, f): return {k: c * a for k, a in f.items()}


def mul(f, h):
    out = {}
    for k, a in f.items():
        for m, b in h.items():
            q = tuple(i + j for i, j in zip(k, m)); out[q] = out.get(q, 0) + a * b
    return out


def diff(f, j): return {k[:j] + (k[j] - 1,) + k[j + 1:]: a * k[j] for k, a in f.items() if k[j]}


def kin(f): return add(*(diff(diff(f, j), j) for j in range(3)))
def form(f, h): return add(*(mul(diff(f, j), diff(h, j)) for j in range(3)))


P, CC = -1.5, 0.3 + 0.75j


def rates(z, tau, U, beta=1.0):
    """The derivative by z = 1/a of each order of tau, from the constraint of Ties.lean. U/(beta z) is taken out of the order 0."""
    full = [add(tau[0], scale(1 / (beta * z), U))] + tau[1:]
    v = []                                           # derivative by the logarithm of the size, order by order
    for n in range(TOP + 1):
        r = add(scale(-1j, kin(full[n])), *(form(full[k], full[n - k]) for k in range(n + 1)))
        if n == 0: r = add(r, scale(z ** -4, U))
        else:
            w = second(z, full, v, n - 1, U, beta)
            r = add(r, scale(1j, w), scale(1j * P - 2 * CC, v[n - 1]), *(scale(-1, mul(v[k], v[n - 1 - k])) for k in range(n)))
        v.append(scale(z ** 3 / beta, r))
    out = [scale(-1 / z, f) for f in v]
    out[0] = add(out[0], scale(1 / (beta * z * z), U))
    return out, v


def second(z, full, v, n, U, beta):
    """The second derivative by the logarithm of the size: the derivative of the equation for v."""
    r = add(scale(-1j, kin(v[n])), *(scale(2, form(v[k], full[n - k])) for k in range(n + 1)))
    if n == 0: r = add(r, scale(4 * z ** -4, U))
    else:
        w0 = second(z, full, v, 0, U, beta)             # and one derivative more, for the order 1
        third = add(scale(-6, w0), scale(-9, v[0]), scale(z ** 3 / beta, add(scale(-1j, kin(w0)), scale(2, form(w0, full[0])), scale(2, form(v[0], v[0])), scale(16 * z ** -4, U))))
        r = add(r, scale(1j, third), scale(1j * P - 2 * CC, w0), scale(-2, mul(v[0], w0)))
    return add(scale(-3, v[n]), scale(z ** 3 / beta, r))


def step(z, tau, h, U):
    k1, _ = rates(z, tau, U)
    k2, _ = rates(z + h / 2, [add(f, scale(h / 2, g)) for f, g in zip(tau, k1)], U)
    k3, _ = rates(z + h / 2, [add(f, scale(h / 2, g)) for f, g in zip(tau, k2)], U)
    k4, _ = rates(z + h, [add(f, scale(h, g)) for f, g in zip(tau, k3)], U)
    return [add(f, scale(h / 6, a), scale(h / 3, b), scale(h / 3, c), scale(h / 6, d)) for f, a, b, c, d in zip(tau, k1, k2, k3, k4)]


def run(waves, widths, end=0.05, n=300):
    """From size 1 to size 1/end, without ties at the start and without corrections."""
    U = {tuple(2 * (i == j) for i in range(3)): a * a for j, a in enumerate(waves) if a}
    tau = [{tuple(2 * (i == j) for i in range(3)): w for j, (a, w) in enumerate(zip(waves, widths)) if a}, {}, {}]
    z, h = 1.0, (end - 1.0) / n
    for i in range(n):
        if i == n // 2:                                 # the formula for the second derivative against a difference
            _, v = rates(z, tau, U)
            full = [add(tau[0], scale(1 / z, U))] + tau[1:]
            (_, up), (_, down) = (rates(z + d, step(z, tau, d, U), U) for d in (1e-4, -1e-4))
            for m in (0, 1):
                gap = add(second(z, full, v, m, U, 1.0), scale(z / 2e-4, add(up[m], scale(-1, down[m]))))
                assert max(abs(a) for a in gap.values()) < 1e-4 * max(abs(a) for a in v[m].values())
        tau = step(z, tau, h, U); z += h
    return tau


def largest(f, m, s): return max([abs(a) * math.prod(q ** i for q, i in zip(s, k)) for k, a in f.items() if sum(i > 0 for i in k) == m] or [0.0])


print("1. Three waves, the whole constraint up to the second order, from size 1 to size 20")
waves = (1.0, 1.7, 0.6)
widths = [complex(random.uniform(-.3, .3), a ** 3 / 2 * random.uniform(.8, 1.2)) for a in waves]
tau = run(waves, widths)
s = [(4 * tau[0][tuple(2 * (i == j) for i in range(3))].imag) ** -0.5 for j in range(3)]     # the spread of each amplitude
print("   largest term that has 1, 2 or 3 waves, for amplitudes of the usual size")
for k in range(TOP + 1): print(f"   order {k}:  " + "  ".join(f"{largest(tau[k], m, s):9.4f}" for m in (1, 2, 3)))
assert largest(tau[0], 2, s) == 0 and largest(tau[1], 3, s) == 0 and largest(tau[1], 2, s) > 1e-2 and largest(tau[2], 3, s) > 1e-2
print("   the order n ties n + 1 waves and no more: ok")
pair = run(waves[:2] + (0,), widths)
for k in ((2, 2, 0), (4, 0, 0), (0, 4, 0)): assert abs(pair[1][k] - tau[1][k]) < 1e-9 * abs(tau[1][k])
print("   in the first order two waves are tied as if there were no third one: ok")

print("\n2. All ties together, for all waves that are longer than the horizon")
f = lambda r: (1 + 3 * r + r * r) ** 2 / (4 * (1 + r) ** 6)
N = 20000                                               # r = x/(1 - x)
total = sum(f(x / (1 - x)) / (1 - x) ** 2 for x in ((i + 0.5) / N for i in range(N))) / N
assert abs(total - 41 / 120) < 1e-6
share = 41 / 120 / (128 * math.pi ** 4)
print(f"   sum over the second wave: {total:.6f}, and 41/120 = {41 / 120:.6f}: ok")
print(f"   part of the state that is not a product: {share:.3e} (kappa H^2)^2 for each factor e in wavelength and each pair of kinds of waves")
print("ok")
