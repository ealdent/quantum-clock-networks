"""Create or check rational guarantees for ALARM-GRID.
The optimizer only proposes weights. The checker uses standard-library integers.
Run with --solve to regenerate. Default reads and rigorously checks the witness.
"""
from fractions import Fraction as F
from math import ceil, factorial
from pathlib import Path
import json
import sys

OUT = Path(__file__).with_name("alarm-grid.json")
S = 10**20
UNIT = 10**14


def nticks(a, n, h):
    return ceil((F(22, 7)*n-a)/h)+1


def cosine(theta):
    """First 26 terms through degree 50. Floor intermediate positive terms."""
    assert 0 <= theta <= 4 and S*4**52 < factorial(52)
    den = theta.denominator**2
    num = theta.numerator**2
    t = total = S
    for k in range(1, 26):
        t = t*num // (den*(2*k)*(2*k-1))
        total += t if k % 2 == 0 else -t
    # Each term contributes < 1 rounding unit. The rounded errors satisfy
    # e_k <= 1+16*e_{k-1}/((2k)(2k-1)); e_1 <= 1, e_k <= 3.
    return total


def row(theta, n):
    """For j=1..n give integers within 2000*n^2 units of S*cos(j*theta)."""
    x = cosine(theta)
    assert abs(x) <= S+80
    u, v = S, x
    out = [v]
    for _ in range(1, n):
        u, v = v, (2*x*v)//S-u
        assert abs(v) <= 2*S
        out.append(v)
    return out


def raw(x):
    return [max(0, round(float(k)*UNIT)) for k in x]


def propose(a, n, h, top):
    import numpy as np
    from scipy.optimize import linprog
    t = float(a)+np.arange(nticks(a, n, h))*float(h)
    z = np.cos(t[:, None]*np.arange(1, n+1)/n)
    active = set(range(0, len(t), max(1, int(1/float(h)))))
    active.add(len(t)-1)
    for _ in range(100):
        idx = sorted(active)
        M = z[idx, :]
        if top:
            M = np.vstack((M, np.eye(n)[-1]))
        res = linprog(np.r_[np.zeros(n), 1.], np.c_[M, -np.ones(len(M))],
                      np.zeros(len(M)), [np.r_[np.ones(n), 0.]], [1.],
                      bounds=[(0, None)]*n+[(None, None)], method="highs",
                      options={"primal_feasibility_tolerance": 1e-9,
                               "dual_feasibility_tolerance": 1e-9})
        assert res.success, res.message
        y = z@res.x[:n]
        extra = np.where((y > res.fun+3e-9) &
                         (y >= np.r_[-2, y[:-1]]) & (y >= np.r_[y[1:], -2]))[0]
        if not len(extra):
            if top:
                return raw(res.x[:n])
            w = raw(-res.ineqlin.marginals)
            return [[i, m] for i, m in zip(idx, w, strict=True) if m > 0]
        active.update(extra.tolist())
    raise AssertionError("exchange did not finish")


def produce(n=128, h=F(1, 32)):
    for a in map(F, ["1/4", "1/2", 1, "3/2", 2, "5/2", 3]):
        print("solving", a, flush=True)
        yield {"a": str(a), "N": n, "step": str(h),
               "delays": propose(a, n, h, False), "energies": propose(a, n, h, True)}


def verify(item):
    a, n, h = F(item["a"]), item["N"], F(item["step"])
    p, y = item["energies"], dict(item["delays"])
    assert 0 < a <= 3 and 10 <= n <= 10000 and 0 < h < 1
    assert len(p) == n and sum(p) > 0 and sum(y.values()) > 0
    assert all(type(m) is int and m >= 0 for m in [*p, *y.values()])
    count = nticks(a, n, h)
    assert all(type(t) is int and 0 <= t < count and a+t*h <= 6*n-a
               for t in y)
    d = [0]*n
    s = S*p[-1]
    for t in range(count):
        val = row((a+t*h)/n, n)
        s = max(s, sum(k*m for k, m in zip(val, p, strict=True)))
        if t in y:
            d = [k+y[t]*m for k, m in zip(d, val, strict=True)]
    error = F(2000*n*n, S)
    low = max(F(0), F(min(d), S*sum(y.values()))-error)
    top = F(s, S*sum(p))+error+h**2/8
    high = min(F(1), top+(a/(6*n-a))**2)
    assert low <= high
    return (1-high)/2, (1-low)/2


def fmt(x, up=False):
    n = ceil(x*10**8) if up else int(x*10**8)
    return f"{n//10**8}.{n%10**8:08d}"


if __name__ == "__main__":
    if "--solve" in sys.argv:
        items = list(produce())
        for z in items:
            verify(z)
        OUT.write_text(json.dumps(items, separators=(",", ":"))+"\n")
    values = json.loads(OUT.read_text())
    assert len(values) == 7
    for z in values:
        left, right = verify(z)
        print(z["a"], fmt(left), fmt(right, True))

