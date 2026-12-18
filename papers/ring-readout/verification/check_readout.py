"""Finite decoder, mode, path and Gram checks. Python 3.10+, standard library.

Indices start at zero. Grid angles are in quarter turns. All branch weights
are unconditional: summing probabilities includes every branch.
"""
from cmath import exp
from collections import Counter
from itertools import combinations, product
from math import dist, sqrt


def close(x, y):
    assert abs(x - y) < 2e-11, (x, y)


def charges(z):
    return tuple(1 + z[j] - z[j-1] for j in range(len(z)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def turns(n):
    return [(0,) + t for t in product(range(4), repeat=n-1)]


def code(t):
    return tuple((t[(j+1) % len(t)] - a) % 4 for j, a in enumerate(t))


def receiver(state, grid):
    """Map the central +/- directions to different registers, then Fourier."""
    n = len(grid[0])
    reg = {charges(z)[1:]: amp for z, amp in state.items() if len(set(z)) > 1}
    a, b = state[(0,)*n], state[(1,)*n]
    reg[(1,)*(n-1)] = (a+b) / sqrt(2)
    reg[(3,)*(n-1)] = (a-b) / sqrt(2)
    assert len(reg) == 2**n
    return [abs(sum(amp * 1j**(dot(key, t[1:]) % 4)
                    for key, amp in reg.items()))**2 / len(grid) for t in grid]


def compress(u, v, keep_first, sign):
    # Project the remote qubit onto X, then correct the sign and orientation.
    result = [0j, 0j]
    for a in (0, 1):
        amp = 1j**(-(a*u + (1-a)*v) % 4) / sqrt(2)
        measured = 1-a if keep_first else a
        kept = 1-measured
        index = kept if keep_first else 1-kept
        result[index] += amp * (-1)**(sign*(measured+index)) / sqrt(2)
    return result


def teleport(q, i, j):
    # One Bell pair, CNOT, Hadamard, computational results i,j, X^j then Z^i.
    out = [0j, 0j]
    for a, b in product(range(2), repeat=2):
        if (b ^ a) == j:
            dest = b ^ j
            out[dest] += q[a] * (-1)**(a*i + i*dest) / 2
    return out


def triangle():
    grid = turns(3)
    words = list(product(range(2), repeat=3))
    joint, reversed_sign, success = [0.]*3, [0.]*3, 0.
    for t in grid:
        state = {z: 1j**(-dot(charges(z), t) % 4)/sqrt(8) for z in words}
        direct = receiver(state, grid)
        close(sum(direct), 1)
        # Keep the two signals incident to station 2 there. Send edge 0 to 2.
        for signs in words:
            a = compress(t[0], t[1], False, signs[0])
            b = compress(t[1], t[2], False, signs[1])
            c = compress(t[2], t[0], True, signs[2])
            for i, j in product(range(2), repeat=2):
                sent = teleport(a, i, j)
                received = {z: sent[z[0]] * b[z[1]] * c[z[2]] for z in words}
                p = receiver(received, grid)
                close(sum(p), 1/32)
                for prob, expected in zip(p, direct, strict=True):
                    close(prob, expected/32)
        for prob, estimate in zip(direct, grid, strict=True):
            success += prob * (estimate == t) / len(grid)
            for j, (k, h) in enumerate(zip(code(t), code(estimate), strict=True)):
                joint[j] += prob * (1j**(k-h)).real / len(grid)
                reversed_sign[j] += prob * (1j**(k+h)).real / len(grid)
    for j in range(3):
        close(joint[j], (1+sqrt(2))/4)
        close(reversed_sign[j], 0)  # negative control for the angle convention
    close(success, (6+sqrt(2))**2/(8*16))
    print("Triangle: all 16 settings x 32 branches x 16 decoded outcomes agree")
    print("Mean cosine per edge %.10f, reversed-sign control zero" % joint[0])


def joint_scores():
    for n in range(3, 13):
        hist = Counter(charges(z) for z in product(range(2), repeat=n))
        assert len(hist) == 2**n-1 and hist[(1,)*n] == 2
        optimum = .5 + (sqrt(2)-1)*2**(1-n)
        for j in range(n):
            weights = Counter()
            for x, multiplicity in hist.items():
                y = list(x)
                y[j] += 1
                y[(j+1) % n] -= 1
                if (count := hist[tuple(y)]):
                    weights[count * multiplicity] += 1
            assert weights == {1: 2**(n-1)-2, 2: 2}
            close(sum(sqrt(k)*v for k, v in weights.items())/2**n, optimum)
        if n <= 6:
            grid = turns(n)
            labels = list(map(code, grid))
            assert len(set(labels)) == 4**(n-1)
            assert all(sum(k) % 4 == 0 for k in labels)
            # At the origin. Other inputs translate the output grid.
            state = {z: 1/sqrt(2**n) for z in product(range(2), repeat=n)}
            p = receiver(state, grid)
            close(sum(p), 1)
            close(p[0], (2**n-2+sqrt(2))**2/(2**n * len(grid)))
            for j in range(n):
                close(sum(q*(1j**k[j]).real for q, k in zip(p, labels)), optimum)
            print(f"N={n} codewords={len(grid)} success={p[0]:.10f} score={optimum:.10f}")
    print("Mode weights verified on every edge for N=3..12")


def damped_receiver():
    """Compare all reported probabilities off the grid and check completeness."""
    s = sqrt(2)-1
    for n in range(3, 7):
        grid = turns(n)
        words = list(product(range(2), repeat=n))
        alpha = tuple(0.37*j*j for j in range(n))  # radians
        state = {z: exp(-1j*dot(charges(z), alpha))/sqrt(2**n) for z in words}
        direct = receiver(state, grid)
        rows = []
        for t, prob in zip(grid, direct, strict=True):
            k = code(t)  # reports -k in quarter turns
            bra = [1j**(-dot(k, z) % 4)/sqrt(2*len(grid)) for z in words]
            for corner in (-1, 0):  # damp the all-ones or all-zeros amplitude
                row = bra.copy()
                row[corner] *= s
                close(abs(dot(row, state.values()))**2, prob/2)
                rows.append(row)
        dark = [sqrt(s)] + [0]*(len(words)-2) + [-sqrt(s)]
        close(abs(dot(dark, state.values()))**2, 0)
        rows.append(dark)
        # Include the dark outcome when testing the entire word space.
        columns = list(zip(*rows, strict=True))
        for i, x in enumerate(columns):
            for j, y in enumerate(columns[:i+1]):
                close(dot((a.conjugate() for a in x), y), int(i == j))
    print("Damped receiver complete, all reports agree for one off-grid input per N=3..6")


def transpose(pair, sites):
    a, b = map(list, pair)
    for site in sites:
        a[site], b[site] = b[site], a[site]
    return ''.join(a), ''.join(b)


def split(pair, site, *through):
    x, y = transpose(pair, [site])
    path = [x, *through, y]
    return [transpose(leg, [site]) for leg in zip(path, path[1:])]


def digit(z):
    return ''.join(str(2*a+b) for a, b in zip(z, z[1:]+z[:1]))


def paths():
    first, middle, last = split(('000', '333'), 1, '110', '223')
    legs = split(first, 2, '122') + [middle] + split(last, 2, '211')
    assert legs == [('012', '120'), ('120', '132'), ('120', '213'),
                    ('201', '213'), ('213', '321')]
    reached = {digit((a, a ^ b, a ^ c)) for a, b, c in product(range(2), repeat=3)
               if b or c}
    assert reached == {v for leg in legs for v in leg} and len(reached) == 6

    for n in range(4, 10):
        for e, f in combinations(range(n), 2):
            if f-e in (1, n-1):
                continue
            # Site j+1 sees digits from bits j and j+1.
            sites = [(f-1) % n, f]
            used = set()
            for initial in [0, 1]:
                def label(*flips):
                    return digit(tuple(initial ^ (i in flips) for i in range(n)))
                corner, u, v, double = label(), label(e), label(f), label(e, f)
                assert transpose((u, v), sites) == (double, corner)
                assert transpose((corner, double), sites) == (v, u)
                for x in (u, v):
                    assert set(transpose((x, corner), sites)) == {x, corner}
                    assert set(transpose((x, double), sites)) == {x, double}
                    used.add(frozenset(('center', x)))
                    used.add(frozenset((x, double)))
            assert len(used) == 8
    print("Triangle path and two-edge transpose steps verified (N=4..9)")


def gram_loss(t):
    """Evaluate the Section 6 witness in the five-vector relaxation."""
    m = 1/sqrt(1+t*t)
    q = t*m
    a, d = (1, 0, 0), (0, 1, 0)
    b = (2*m*m-1, 2*m*q, 0)
    direction = tuple(sum(coords) for coords in zip(a, b, d, strict=True))
    scale = m/sqrt(dot(direction, direction))
    u, v = [(scale*direction[0], scale*direction[1], sign*q) for sign in (1, -1)]
    c = tuple((x+y)/sqrt(2) for x, y in zip(a, d, strict=True))
    for vector in (a, b, u, v, d, c):
        close(dot(vector, vector), 1)
    close(dot(a, d), 0)
    # Check invariance of the entire real four-word Gram under transposing f.
    words = {(0, 0): a, (1, 0): u, (0, 1): v, (1, 1): b}
    for i, j, k, l in product(range(2), repeat=4):
        close(dot(words[i, j], words[k, l]), dot(words[i, l], words[k, j]))
    loss = sum(dist(s, b)**2 + sqrt(2)*dist(s, c)**2 for s in (u, v))
    close(loss, 4*(1+sqrt(2)-sqrt(5+4*t+t*t)/(1+t*t)))
    return loss


def deficit():
    # Bisect the increasing cubic on an interval bracketing its positive root.
    lo, hi = 0., 1.
    for _ in range(55):
        t = (lo+hi)/2
        if t*(t+3)**2 < 2:
            lo = t
        else:
            hi = t
    t = (lo+hi)/2
    close(t*(t+3)**2, 2)
    kappa = gram_loss(t)
    assert gram_loss(0) > kappa and gram_loss(1) > kappa
    c0 = kappa/(4*(sqrt(2)-1))
    slope = (1-0.05/(2*c0))/2
    close(kappa, 0.36204997867074873)
    close(c0, 0.2185164921909528)
    close(slope, 0.44279607971614)
    print(f"Five-vector Gram witness verified at t={t:.10f}")
    print(f"Deficit coefficients kappa={kappa:.10f}, c0={c0:.10f}, 95% slope={slope:.10f}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are disabled. Run without -O.')
    triangle()
    joint_scores()
    damped_receiver()
    paths()
    deficit()
