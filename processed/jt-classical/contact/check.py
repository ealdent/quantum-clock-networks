"""Outward-rounded bounds. Only fractions and integer square roots enter assertions."""
from fractions import Fraction as Q
from math import isqrt

PI_L=Q('3.14159265358979323846')
PI_H=Q('3.14159265358979323847')
E=Q(1,10**6)

def G(x):
    return Q(0) if x<=0 else x*x/2 if x<=1 else x-Q(1,2)

def gap(h):
    return (G(h-1)-G(h-4))/3

def strain(u, outer):
    z=1600*u*u if outer else u*u/7
    return (1 if outer else -1)*100*(z-1)/(1+z)

def box(outer,d,n=6,N=2048):
    # j includes all spectator memory occupations and the interpolated
    # level used to integrate the finite difference. In the infall
    # writing region 1<=h<=100 the response lies between 1/2 and 4.
    # Outward with 1<=h<=100 the response lies between -199 and 4.
    jl=Q('.001')+d+n*E*((-199 if outer else Q(1,2))-Q(5,2))/3
    jh=Q('.001')+d+n*E/2
    assert 0<jl<jh<Q('.063')
    # Enclose actual integral by ending at (or extending to) zero weight.
    left,right=(Q('.024'),Q('2.49')) if outer else (Q('.025'),Q('2.62'))
    assert strain(left if outer else right,outer)<=1
    assert strain(right if outer else left,outer)>=5
    assert jh**2*right**2<Q('.144')
    # W is decreasing with j on this rectangle. u affects gap and
    # W separately, so use independent extrema for each rectangle.
    scale=10**13
    def f(j,u,upper):
        z=Q('.144')**2/(4*j*j)-1+Q('.088')*u*u+j*j*u**4/4
        v=isqrt((scale*scale*z.denominator)//z.numerator)
        assert v*v*z<=scale**2<(v+1)**2*z
        return Q(v+int(upper),scale)
    step=(right-left)/N
    lo=hi=Q(0)
    x=left
    gx=gap(strain(x,outer))
    for i in range(N):
        y=x+step
        gy=gap(strain(y,outer))
        assert 0<=gx<=1 and 0<=gy<=1
        # Second outward rounding prevents giant common denominators
        # from the rational strain response.
        lo+=(scale*min(gx,gy)*f(jl,y,False))//1
        hi+=-((-scale*max(gx,gy)*f(jh,x,True))//1)
        x,gx=y,gy
    return lo*step/scale,hi*step/scale

def display(t):
    return (t[0]*1000000//1,-((-t[1])*1000000//1))

def main():
    for outer in (False,True):
        name='large-radius record' if outer else 'infall record'
        x=box(outer,Q(0))
        y=box(outer,Q('.0586'))
        print(name,'1 to 6 pairs, microradians',display(x),display(y))
        dx=x[1]
        dy=max(abs(y[0]-PI_H),abs(y[1]-PI_L))
        assert dx<Q('.036') and dy<Q('.068')
        assert Q('.65')-Q(3,80)*(dx*dx+dy*dy)>Q('.6492')
        # Exact resonance is optional. Use IVT for a one-pair design.
        yl=box(outer,Q('.056'),n=1,N=512)
        yh=box(outer,Q('.061'),n=1,N=512)
        print('  Resonance brackets',display(yl),display(yh))
        assert yl[1]+dx<PI_L and yh[0]+x[0]>PI_H
    for h in range(-1000,1001):
        z=Q(h,10)
        assert 0<=gap(-z)<=1 and 0<=gap(z)<=1
        for q in (1,4):
            for w in (1,4):
                a=max(0,min(1,z-q))
                b=max(0,min(1,-z-w))
                assert not a*b
                for sign in (-1,1):
                    val=sign*z-Q(1,2)-G(z-q)-G(-z-w)
                    assert -199<=val<=4
                    assert val==sign*z-Q(1,2)+Q(a*a+b*b,2)-(z-q)*a-(-z-w)*b
                    assert -2<=sign-a+b<=2
    print('16008 contact evaluations and both phase boxes passed.')

if __name__=='__main__':
    main()
