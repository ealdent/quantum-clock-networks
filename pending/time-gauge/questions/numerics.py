#!/usr/bin/env python3
"""Numerical tests of the study: build a clock from its questions alone, order its readings, and read the volume of an expanding universe with a blur. Floating-point numbers, standard library only."""
from cmath import exp, phase
from math import cos, pi, sqrt
from random import Random

RNG = Random(11)


def gauss():
    return complex(RNG.gauss(0, 1), RNG.gauss(0, 1))


def dot(a, b):
    return sum(x.conjugate() * y for x, y in zip(a, b))


def norm(a):
    return sqrt(dot(a, a).real)


def act(m, v):
    return [sum(x * y for x, y in zip(row, v)) for row in m]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, c)) for c in cols] for row in a]


def dagger(m):
    return [[x.conjugate() for x in c] for c in zip(*m)]


def frame(vectors):
    """Orthonormal vectors with the same span."""
    out = []
    for v in vectors:
        for _ in range(2):
            for e in out:
                c = dot(e, v)
                v = [x - c * y for x, y in zip(v, e)]
        if norm(v) > 1e-9:
            out.append([x / norm(v) for x in v])
    return out


# 1. A clock of dimension 3 and a rest of dimension 2 are hidden by a random unitary matrix of the whole space. Only the matrices of the questions are used to find them again.
def rebuild(readings, clock=3, rest=2):
    size = clock * rest
    hide = frame([[gauss() for _ in range(size)] for _ in range(size)])
    states = [frame([[gauss() for _ in range(clock)]])[0] for _ in range(readings)]
    # Column u of `true[r]` is the hidden state "the clock is at r and the rest in the state u".
    true = [dagger([act(dagger(hide), [c[i] * (1 if u == j else 0) for i in range(clock) for j in range(rest)]) for u in range(rest)]) for c in states]
    true = [[[x.conjugate() for x in row] for row in m] for m in true]
    ask = [mul(m, dagger(m)) for m in true]
    base = frame(list(zip(*ask[0])))
    put = []
    for e in ask:
        cols = [act(e, b) for b in base]
        put.append(list(zip(*[[x / norm(cols[0]) for x in c] for c in cols])))
    loops = 0.0
    for a in put:
        for b in put:
            m = mul(dagger(a), b)
            loops = max(loops, abs(m[0][1]), abs(m[1][0]), abs(m[0][0] - m[1][1]))
    state = [gauss() for _ in range(size)]
    old = [act(dagger(m), state) for m in true]
    new = [act(dagger(m), state) for m in put]
    # One matrix U for all readings: it is found at the first reading and tested at all others, where a phase is free.
    u = mul(dagger(put[0]), true[0])
    worst = 0.0
    for a, b in zip(old, new):
        c = act(u, a)
        f = exp(1j * phase(dot(c, b)))
        worst = max(worst, norm([x - f * y for x, y in zip(b, c)]))
    change = max(1 - abs(dot(a, old[0])) / (norm(a) * norm(old[0])) for a in old)
    return loops, worst, change


# 2. Readings at unknown times and in a random order. The two that overlap least are the first and the last. The others follow by their overlap with one of these.
def order(count):
    time = [RNG.uniform(0, 10) for _ in range(count)]
    p = [[1 / (1 + (a - b) ** 2) for b in time] for a in time]
    end = min(range(count), key=lambda i: min(p[i]))
    found = [time[i] for i in sorted(range(count), key=lambda i: -p[end][i])]
    return found == sorted(time) or found == sorted(time, reverse=True)


# 3. The equation without time, x'' = -(1 + K) x with K = T / v^2 + U / v^(2/3), for three levels.
def positive():
    m = [[gauss() / 2 for _ in range(3)] for _ in range(3)]
    return mul(m, dagger(m))


def energy(t, u, v):
    a, b = v ** -2, v ** (-2 / 3)
    return [[a * x + b * y for x, y in zip(r, s)] for r, s in zip(t, u)]


def step(f, v, z, h):
    k1 = f(v, z)
    k2 = f(v + h / 2, [x + h / 2 * k for x, k in zip(z, k1)])
    k3 = f(v + h / 2, [x + h / 2 * k for x, k in zip(z, k2)])
    k4 = f(v + h, [x + h * k for x, k in zip(z, k3)])
    return [x + h / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(z, k1, k2, k3, k4)]


def universe(share, t, u, grow, fall, start=10.0, marks=(10, 100, 1000), end=3000, steps=16):
    """`share` is the size of the contracting part at the start. For each volume in `marks`, a solution of Schrödinger's equation that agrees with the expanding part there is
    compared with the readings at all later volumes. The largest distances are given."""
    h = pi / (2 * steps)  # The packet covers 4 * steps steps.
    z = [(a + share * b) / 2 for a, b in zip(grow, fall)] + [(a - share * b) / 2j for a, b in zip(grow, fall)]

    def timeless(v, z):
        x, y = z[:3], z[3:]
        k = act(energy(t, u, v), x)
        return y + [-(a + b) for a, b in zip(x, k)]

    def schroedinger(v, p):
        return [-1j * (a + b / 2) for a, b in zip(p, act(energy(t, u, v), p))]

    v, path, laws = start, [z], {}
    begin = {round((m - start) / h): m for m in marks}
    last = round((end - start) / h)
    for n in range(last + 2 * steps + 1):
        if n in begin:
            laws[n] = [[a + 1j * b for a, b in zip(z[:3], z[3:])]]
        for m, law in laws.items():
            law.append(step(schroedinger, v, law[-1], h))
        z = step(timeless, v, z, h)
        path.append(z)
        v += h
    packet = [(s, (1 + cos(s * h)) / pi * h * exp(1j * s * h)) for s in range(-2 * steps, 2 * steps + 1)]
    rows = []
    for m, law in laws.items():
        far = [0.0, 0.0]
        for n in range(m + 2 * steps, last + 1, 101):
            blurred = [0j] * 3
            for s, w in packet:
                blurred = [a + w * b for a, b in zip(blurred, path[n + s][:3])]
            for i, seen in enumerate((blurred, [2 * a for a in path[n][:3]])):
                far[i] = max(far[i], norm([a - b for a, b in zip(seen, law[n - m])]))
        rows.append((begin[m], *far))
    return rows


def main():
    worst = [0.0, 0.0, 1.0]
    for _ in range(20):
        a, b, c = rebuild(6)
        worst = [max(worst[0], a), max(worst[1], b), min(worst[2], c)]
    assert worst[0] < 1e-12 and worst[1] < 1e-11 and worst[2] > 1e-3
    print("Clock and rest rebuilt from the questions alone, 20 times with 6 readings:")
    print(f"  loops differ from numbers by at most {worst[0]:.0e}; one matrix fits the histories at all readings up to {worst[1]:.0e}")
    assert all(order(n) for n in (5, 20, 60))
    print("Readings in random order: the overlaps give the order back, up to its direction, for 5, 20 and 60 readings.")
    print("Largest distance to a solution of Schrödinger's equation at all later volumes up to 3000. The state has a length of about 1.")
    print("  contracting part at the start   agree at the volume   blurred reading   sharp reading")
    waves = positive(), positive(), *(frame([[gauss() for _ in range(3)]])[0] for _ in range(2))
    for share in (0.0, 1.0):
        rows = universe(share, *waves)
        for m, blur, sharp in rows:
            print(f"  {share:29.1f} {m:21d} {blur:17.4f} {sharp:15.4f}")
        assert rows[2][1] < rows[1][1] < 1.2 * rows[0][1] and rows[2][1] < 0.1
        assert share == 0 or rows[2][2] > 0.9
    print("PASS")


if __name__ == "__main__":
    main()
