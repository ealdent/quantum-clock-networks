"""Exact matrix and sign tests for three coupled JT registers."""
from fractions import Fraction as Q
from math import prod

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
STR = range(8)
A = (-1, 1)
C = R = T = Q(3, 5)


def sign(x, j):
    return (-1)**((x >> j) & 1)


def walsh(x, k):
    return (-1)**((x & k).bit_count())


def source(a, x, style):
    z, u, v = (sign(x, i) for i in range(3))
    if style == 'encoded':
        return (1 + a*C*z)*(1 + R*z*u)*(1 + R*z*v)/8
    if style == 'repeated':
        return (1 + a*C*z)*(1 + a*C*u)*(1 + a*C*v)/8
    assert style == 'no_bias'
    return (1 + a*C*z)/8


def add(terms):
    re, im = ZERO
    for x, y in terms:
        re += x
        im += y
    return re, im


def scale(z, a):
    return z[0]*a, z[1]*a


def mul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def star(z):
    return z[0], -z[1]


def phase(m):
    return Q(1-m*m,1+m*m), Q(2*m,1+m*m)


def transport(vec, diag):
    # Hadamard basis transform, with normalized overlaps squared 1/8.
    kernel = [scale(add(scale(vec[k.bit_count()], walsh(x,k))
                        for k in STR), Q(1,8)) for x in STR]
    return {(x,y): add(scale(mul(kernel[x^z],star(kernel[y^z])),diag[z])
                       for z in STR) for x in STR for y in STR}


def coeffs(vec):
    a, b, c, d = vec
    dot = lambda i,j: mul(i,star(j))[0]
    return [Q(1), (dot(a,b)+2*dot(b,c)+dot(c,d))/4,
            (2+dot(a,c)+dot(b,d))/4, (dot(a,d)+3*dot(b,c))/4]


def test(pair, style, pinched):
    law = {(a,x): source(a,x,style) for a in A for x in STR}
    for a in A:
        assert sum(law[a,x] for x in STR) == 1
        for x in STR:
            assert law[a,x] == law[-a,7^x] and law[a,x]*(1-T)>0
    diag, calc = {}, {}
    hidden = False
    for a,vec in zip(A,pair):
        assert all(mul(z,star(z)) == ONE for z in vec)
        weights = [law[a,x] if not pinched else (law[a,x]+law[-a,x])/2
                   for x in STR]
        output = transport(vec, weights)
        for x in STR:
            for y in STR:
                q = output[x,y]
                flag_avg = scale(add(scale(q, walsh(x^y,f)) for f in STR), Q(1,8))
                if x != y:
                    hidden |= q != ZERO
                    assert flag_avg == ZERO
                else:
                    assert q == flag_avg and q[1] == 0 and q[0] > 0
                    diag[a,x] = q[0]
        f = coeffs(vec)
        for k in STR:
            calc[a,k] = sum(diag[a,x]*walsh(x,k) for x in STR)
            incoming = sum(weights[x]*walsh(x,k) for x in STR)
            assert calc[a,k] == incoming*f[k.bit_count()]
    return [sum(calc[a,k] for a in A)/2 for k in STR], hidden


def main():
    trials = [
        ((ONE,(-1,0),ONE,(-1,0)),(ONE,)*4),
        (tuple(phase(t) for t in [0,-11,1,-13]),
         tuple(phase(t) for t in [0,2,3,4])),
        (tuple(phase(t) for t in [1,3,-7,5]),
         tuple(phase(t) for t in [-2,-9,2,7]))
    ]
    seen = False
    count = 0
    for pair in trials:
        for style in ('encoded','repeated','no_bias'):
            full, h = test(pair, style, False)
            deco, _ = test(pair, style, True)
            seen |= h
            assert all((deco[k] == 0 if k.bit_count()%2 else deco[k] == full[k])
                       for k in STR)
            if style=='no_bias':
                assert full[2] == full[4] == 0
            if pair == trials[0] and style=='encoded':
                assert full[1] == C and full[2] == full[4] == C*R
                assert full[3] == full[5] == R
                assert Q(1,2)+(full[1]+full[2]+full[4]-full[7])/8 == Q('0.638')
            count += len(STR)*2*2
    assert seen
    # Positive sheet action including the full negative strain range.
    assert Q('.001')-6*Q('.000001')*(Q(5,6)+Q(199,3))>0
    print(count,'conditional character moments, exact flag averages, '
          'hidden coherence and perfect phase limit checked.')


if __name__=='__main__':
    main()
