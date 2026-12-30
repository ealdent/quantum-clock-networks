"""Integer and rational certificate for FIFTH. No optimizer or third-party imports.

Coordinates below are proposal data. Every assertion is checked independently.
The two inverse bounds use the maximum absolute row sum, acting on independent
matrix entries with the max norm. Do not run with Python optimization enabled.
"""
from fractions import Fraction as Q


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

N = 10
SIZE = range(N)
LOWER = [(i, j) for i in SIZE for j in range(i)]
TRI = [(i, j) for i in SIZE for j in range(i + 1)]
SPLITS = [(i, j) for i in range(2, N) for j in range(1, i//2 + 1)
          if (i, j) != (9, 4)]
PIN = LOWER.index((4, 0))
GRAM = [(i, i) for i in SIZE] + [
    (2,1), (4,2), (6,1), (8,6), (6,3), (6,0), (3,2), (6,4),
    (6,5), (8,2), (7,0), (4,3), (4,0), (7,5), (1,0)]
FREE = [p for p in TRI if p not in GRAM]
COMM = [(9,9), (8,8), (5,5), (2,2), (1,1), (7,7), (3,3), (9,7),
        (9,2), (9,1), (8,1), (8,3), (9,3), (9,8), (9,4), (5,3),
        (9,0), (5,1), (8,5), (9,5), (7,1), (5,0), (9,6), (3,2),
        (4,4), (8,7), (7,0), (4,3), (5,2), (4,1)]

S = 10**15
# Strict lower triangle, one line per row, scaled by S.
X = [
    332089944066396,
    236713395763707, 0,
    400683295550524, 166917839335446, -234172365910061,
    400000000000000, -665848664607429, 0, 551861403361858,
    574843580648591, 81585646365843, 564050281468361, -333226413455549, -67734431845634,
    150953337128181, 291179929142018, 282192735656495, 0, -166997001792748, -168216067182879,
    357480554269891, 173513717917526, -549136844037279, -77278975044740, 77410985994233,
    226127683194036, -381721676209477,
    85472862085922, 544932363388725, -132910228846825, 504629121610476, 0, -351741702063569,
    208419583167930, -506227698027748,
    157498968077474, 0, -414883367727518, -283797803226432, 231573173537366, -161138216609175,
    753299272676610, 274723896580170, 0]


def matrix(x):
    c = [[0]*N for _ in SIZE]
    for (i, j), a in zip(LOWER, x, strict=True):
        c[i][j], c[j][i] = a, -a
    return c


def equations(x):
    """S**2 times the system at x/S, pin set to 2/5."""
    c = matrix(x)
    return ([sum(c[i][k]*c[k][j] for k in SIZE) + (i == j)*S*S for i, j in GRAM]
            + [c[i][j]*c[j][0] + c[i][i-j]*c[i-j][0] for i, j in SPLITS]
            + [(x[PIN] - 2*S//5)*S])


def derivative(k):
    """Exact central difference for quadratics gives S times one Jacobian column."""
    f = equations([a + (j == k) for j, a in enumerate(X)])
    g = equations([a - (j == k) for j, a in enumerate(X)])
    assert all((a-b) % 2 == 0 for a, b in zip(f, g))
    return [(a-b)//2 for a, b in zip(f, g)]


def commutator(c, pair):
    """S times a column of the commutator map on the missing symmetric entries."""
    u, v = pair
    b = [[0]*N for _ in SIZE]
    b[u][v] = b[v][u] = 1
    return [sum(c[i][k]*b[k][j] - b[i][k]*c[k][j] for k in SIZE) for i, j in COMM]


def inverse_norm(columns):
    """Gauss-Jordan over rationals and a separate exact inverse check."""
    n = len(columns)
    r = range(n)
    eye = [[int(i == j) for j in r] for i in r]
    assert all(len(col) == n for col in columns)
    a = [[Q(col[i], S) for col in columns] + eye[i] for i in r]
    for i in r:
        k = next(j for j in range(i, n) if a[j][i])
        a[k], a[i] = a[i], a[k]
        a[i] = [Q(z, a[i][i]) for z in a[i]]
        for j in r:
            if j != i and a[j][i]:
                a[j] = [u-a[j][i]*v for u, v in zip(a[j], a[i])]
    inv = [row[n:] for row in a]
    for i in r:
        assert a[i][:n] == eye[i]
        for j in r:
            assert sum(x*y for x, y in zip(inv[i], columns[j])) == S*eye[i][j]
    return max(sum(map(abs, row)) for row in inv)


def word(c, dates):
    """Return Gaussian integer numerator of the word at multiples of pi/2.
    Read factors left to right. The two operators are i*C and its translate.
    """
    a, b = [1]+[0]*(N-1), [0]*N
    for t in reversed(dates):
        u, v = [0]*N, [0]*N
        for i in SIZE:
            for j in SIZE:
                r = (1-(i-j)*t) % 4
                z, w = ((a[j], b[j]), (-b[j], a[j]), (-a[j], -b[j]), (b[j], -a[j]))[r]
                u[i] += c[i][j]*z
                v[i] += c[i][j]*w
        a, b = u, v
    return a[0], b[0]


def verify():
    assert len(SPLITS) == 19 and len(set(GRAM)) == len(GRAM) == 25
    assert len(FREE) == len(set(COMM)) == len(COMM) == 30
    c = matrix(X)
    res = Q(max(map(abs, equations(X))), S*S)
    inv = inverse_norm([derivative(k) for k in range(len(LOWER))])
    aux = inverse_norm([commutator(c, pair) for pair in FREE])
    assert res < Q(2, 10**15) and inv < 104 and aux < 16
    # Uniformly in a short interval of pins, including the central pin.
    radius, shift = Q(1, 10**9), Q(1, 10**12)
    assert 104*(res + shift + N*radius**2) < radius
    assert 104*2*N*radius < Q(1, 2)
    assert 16*2*N*radius < 1
    assert min(Q(row[0], S) for row in c[1:]) - radius > Q(8, 100)
    a, b = word(c, [0, 1, 0, 1, 0])
    assert b == 0 and word(c, [1, 0, 1, 0, 1]) == (-a, 0)
    val = Q(a, S**5)
    err = 5*N*radius*(1+N*radius)**4
    assert Q(-303978, 10**6) < val-err < val+err < Q(-303977, 10**6)
    print("PASS 45 equations and 30 missing entries. Rational residual and inverse bounds checked.")
    print("Residual < 2e-15, inverse norms < 104 and < 16, radius 1e-9, pin shift <= 1e-12.")
    print("ABABA in (-0.303978, -0.303977). Ordered +++ difference is ABABA / 16.")


if __name__ == "__main__":
    verify()
