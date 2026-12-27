"""Rational enclosures. Every assertion uses integers or fractions only."""
from fractions import Fraction as Q
from math import isqrt

ONE = Q(1)
SCALE = 10**13
PI_LO, PI_HI = Q('3.14159265358979323846'), Q('3.14159265358979323847')
# Mathlib.Analysis.Real.Pi.Bounds pi_gt_d20 and pi_lt_d20.
EPS = Q('0.000001')


def root(x):
    """sqrt(x) outward rounded."""
    assert x >= 0
    n = isqrt(x.numerator * SCALE**2 // x.denominator)
    l, h = Q(n, SCALE), Q(n + 1, SCALE)
    assert l*l <= x < h*h
    return l, h


def box(jmid, early, late, parts=1024, inner=Q('.016'), outer=Q('.16')):
    """Uniform bounds across both sections and the whole memory spacing."""
    jl, jh = jmid-EPS/2, jmid+EPS/2
    d = outer - inner
    assert 0 < jl < jh < d/2
    assert 0 <= early[0] <= early[1] < late[0] <= late[1]
    assert jh**2 * late[1]**2 < d  # positive exterior normal
    B = (outer+inner)/2

    def edge(j, u, v, low):
        # Decreasing inverse square root in u. Mixed bounds in j
        # hold independently for the constant and quartic terms.
        step = (v-u)/parts
        A = d**2/(4*j**2)-1
        D = (jh if low else jl)**2/4
        total = 0
        for i in range(parts):
            t = u+step*(i+int(low))
            s = ONE/(A+B*t*t+D*t**4)
            total += root(s)[0 if low else 1]
        return total*step
    return edge(jl, early[1], late[0], True), edge(jh, early[0], late[1], False)


def error_pi(interval):
    return max(abs(interval[1]-PI_LO), abs(interval[0]-PI_HI))


def check_score(ex, ey, ideal, local):
    # Fixed sign, c=3/5. cos t >= 1-t²/2.
    p = Q(13,20)-Q(3,80)*(ex*ex+ey*ey)
    q = Q(1,2)+2*(p-Q(1,2))/PI_HI
    assert p > ideal and q > local, (p, q)
    print("  Ideal > %s and relative-angle sign > %s." % (ideal, local))


def print_interval(label, z):
    # Exact outward rounding, no floating point.
    lo, hi = z
    assert 0 <= lo <= hi
    print(f"  {label} in [{lo*10**6//1}, {-((-hi)*10**6//1)}] / 10^6")


def reflected(j):
    # Arithmetic-geometric mean enclosure for the complete two-leg reflection.
    # Ranges in j propagate monotonically through all operations.
    a,b = Q('.149'),Q('.001')
    jl,jh = j-EPS/2,j+EPS/2
    assert a>b>0 and a*b<jl**2<jh**2<(a+b)**2/4
    dl,dh = root(jl**2-a*b)[0],root(jh**2-a*b)[1]
    xl,xh = root(a-b+2*dl)[0], root(a-b+2*dh)[1]
    yl,yh = root(4*dl)[0],root(4*dh)[1]
    assert xl > yh > 0
    Amax = (a+b)**2/(4*jl**2)-1
    assert xl**2/(4*Amax) > b
    for _ in range(5):
        xl,xh,yl,yh = (xl+yl)/2,(xh+yh)/2,root(xl*yl)[0],root(xh*yh)[1]
    return ONE/xh, ONE/yl


def main():
    l,h = Q('.001')-EPS/2,Q('.001')+EPS/2
    alpha,beta = (4*h-l)/15, (4*l-h)/15
    assert alpha>beta>0 and alpha+4*beta==l and 4*alpha+beta==h and h-l==EPS
    for title, first, last, ideal, local in [
        ('Horizon', (Q('.025'),)*2, (Q('2.5'),)*2,Q('.6499'),Q('.5954')),
        ('Whole band', (Q(0),Q('.05')), (Q('2.25'),Q('2.75')),Q('.646'),Q('.593'))]:
        print(title)
        x,y = (box(Q(j), first, last) for j in ('.001','.0596'))
        print_interval('low radians',x)
        print_interval('high radians',y)
        check_score(x[1], error_pi(y),ideal,local)
        if title == 'Horizon':
            assert x[1] <= Q('0.0344') and error_pi(y) <= Q('0.0013')
            print('  Witness.lean phase hypotheses certified for the whole spacing.')

    print('Same-display old-record variant')
    first,last=(Q('.025'),)*2,(Q('2.5'),)*2
    x,y=(box(Q(j),first,last) for j in ('.001','.0396195'))
    print_interval('high radians',y)
    # Source with r=c=.48. The unrelated old fact is B. Bound
    # the ideal and relative-angle reports for the same fixed sign.
    cy = max(abs(y[0]-PI_HI/2),abs(y[1]-PI_LO/2))
    contrast = 1-x[1]**2/2-cy
    old = Q(1,2)+Q('.48')*contrast/4
    new = Q(1,2)+Q('.48')*contrast/8
    assert old>Q('.619') and new>Q('.559')
    assert Q('.96')*contrast/(4*PI_HI)>Q('.076')
    print('  Relative sign old > 57.6%, new > 53.8%.')

    print('Outer reflection with negative interior mass')
    x,y=reflected(Q('.060')),reflected(Q('.032533'))
    print_interval('higher action turns',x)
    print_interval('lower action turns',y)
    ex=2*PI_HI*max(abs(t-2) for t in x)
    ey=2*PI_HI*max(abs(t-Q('2.5')) for t in y)
    check_score(ex,ey,Q('.64999'),Q('.59549'))


if __name__ == '__main__':
    main()
