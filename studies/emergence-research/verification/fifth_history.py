"""Rational history and orientation checks for the enlarged pair in FIFTH.

Run fifth.py first for the root enclosure. No random search is used here.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
from fifth import X, S, SIZE, matrix, verify

A, B = Q(3, 5), Q(4, 5)
ZERO = (0, 0)
ONE = (1, 0)
K = [[(45,0), (60,0), (0,100)],
     [(-60,48), (45,64), (60,0)],
     [(80,36), (-60,48), (45,0)]]
L = range(6)


def times(z, w):
    a, b = z
    c, d = w
    return (a*c-b*d, a*d+b*c)


def add_all(it):
    a, b = 0, 0
    for x, y in it:
        a += x
        b += y
    return (a, b)


def adj(z):
    return z[0], -z[1]


T = [[(K[i][j-3] if i < 3 <= j else adj(K[j][i-3]) if j < 3 <= i else ZERO)
      for j in L] for i in L]


def apply(y, v):
    return [add_all(times(row[j], v[j]) for j in L) for row in y]


def marker():
    for i in L:
        for j in L:
            assert T[i][j] == adj(T[j][i])
            assert add_all(times(T[i][k], T[k][j]) for k in L) == (125**2*(i == j), 0)
    v = [ONE] + [ZERO]*5
    for e in (2, 1, 1, 0):
        v = apply(T, v)
        v = [times(v[j], ((10*j)**e, 0)) for j in L]
    assert Q(v[0][1], 125**4) == Q("1327.104")
    return Q(v[0][1], 125**4)


def orientation(sign):
    phases = [ONE, (0, -1), (-1, 0), (0, 1)]
    v = [ONE] + [ZERO]*5
    y = [[times(T[i][j], add_all(
        times((k+1, 0), phases[(sign*k*(i-j)) % 4]) for k in range(3)))
        for j in L] for i in L]
    for _ in range(4):
        v = apply(y, v)
    assert v[0][1] == 0
    return Q(v[0][0], 125**4)


def local():
    c = matrix(X)
    # Imaginary part of <0| (iC) H (iC) H^3 (iC) |0>.
    a = -Q(sum(c[0][i]*i*c[i][j]*j**3*c[j][0] for i in SIZE for j in SIZE), S**3)
    eps = Q(10, 10**9)
    err = 3*eps*(1+eps)**2*9**4
    assert Q("-9.906") < a-err < a+err < Q("-9.905")
    return a-err, a+err


def toggle(w):
    # Exponents of H after consecutive occurrences of the local involution.
    # An adjacent identical pair cancels.
    return w[:-1] if w and w[-1] == 0 else w+(0,)


def step(states, project):
    out = defaultdict(int)
    for (u, v, i, j), n in states.items():
        if project:
            out[u, v, i, j] += n
            out[toggle(u), v, i+1, j] += (-1)**j*n
            out[u, toggle(v), i, j+1] += n
        else:
            # A leading Hamiltonian kills the corresponding bra.
            # Only bidegree (4,4) is needed for the coefficient.
            if u and sum(u) < 4:
                out[u[:-1]+(u[-1]+1,), v, i, j] += n
            if v and sum(v) < 4:
                out[u, v[:-1]+(v[-1]+1,), i, j] += n
    return {k:n for k,n in out.items() if n}


def expansion():
    states = {((), (), 0, 0):1}
    for _ in range(8):
        states = step(step(states, True), False)
    states = step(states, True)
    a = {(1,3,0):1, (3,1,0):-1}
    b = {(1,1,2,0):1, (2,1,1,0):-1}
    result = defaultdict(int)
    for (u,v,i,j), n in states.items():
        if u in a and v in b:
            result[i,j] += n*a[u]*b[v]
    assert dict(result) == {(3,4):-60, (5,4):-4, (3,6):-4}
    diff = -Q(4, 2**9)*sum(n*A**i*B**j for (i,j), n in result.items())
    assert diff == A**3*B**4/2
    return diff


def check():
    verify()
    assert orientation(1)-orientation(-1) == Q("-50.9607936")
    b = marker()
    lo, hi = local()
    scale = 2*expansion()*b/factorial(8)
    assert Q("-0.02885") < lo*scale < hi*scale < Q("-0.02884")
    print("PASS marker unitary, fourth-moment reflection test, eighth-order expansion.")
    print("Coefficient in D_plus minus D_minus is between 0.02884 and 0.02885.")


if __name__ == "__main__":
    check()
