"""Rational shell checks, independent of the Lean algebra."""
from fractions import Fraction as Q
from math import asinh, cosh, factorial, fsum, log, log1p, sinh, sqrt


def return_coefficients(r):
    u=(99*r*r+5*r-6)/100
    du=(198*r+5)/100
    d=(u+1)*(u-Q(1,2))
    n=r*du/2
    dn=(396*r+5)/200
    h=2*dn*d-n*du*(2*u+Q(1,2))
    return d-n*n,h,2*d*n-r*h


def polynomial(fn, degree):
    # Newton interpolation in powers of (r-2). Degrees <= 6 by construction.
    table=[fn(Q(2+i)) for i in range(degree+1)]
    coeff=[Q(0)]*(degree+1)
    basis=[Q(1)]
    for n in range(degree+1):
        for j,c in enumerate(basis):
            coeff[j]+=c*table[0]/factorial(n)
        basis=[x-y*n for x,y in zip([0]+basis,basis+[0])]
        table=[b-a for a,b in zip(table,table[1:])]
    return coeff


def kin(B,d,r,j):
    return d**2*r**4/(4*j*j)-r**4+B*r*r+j*j/4


def audit():
    for i in range(3):
        ps=polynomial(lambda r: return_coefficients(r)[i],6)
        assert min(ps)>=0 and ps[0]>0
        for k in range(101):
            x=Q(k,100)
            assert sum(p*x**j for j,p in enumerate(ps))==return_coefficients(x+2)[i]
    count=0
    for r in [Q(1)+Q(k,8) for k in range(21)]:
        for w in [Q(1,8),Q(1,2),Q(3,4)]:
            for l in [Q(1),Q(9,8),Q(3,2)]:
                d=l*l-w*w
                B=r*r-(l*l+w*w)/2
                stop=r*(l-w)
                assert kin(B,d,r,stop)==0
                K=2*r*r*l*w/stop
                for i in range(1,9):
                    j=stop*Q(i,8)
                    assert kin(B,d,r,j)>=K*(stop-j)
                    if B>=0 and (r*Q(i,8))**2>=r*r-w*w:
                        assert stop>=d/2
                        y=r*Q(i,8)
                        assert kin(B,d,y,j)>=kin(B,d,y,stop)
                        assert kin(B,d,y,stop)==B*y*y*(1-y*y/r**2)+stop**2/4*(1-y**4/r**4)
                    count+=1
    for n in range(2,302):
        # Multiply the two actions by I. Tensor momentum shift is (1,-1).
        D=Q(5,2)-Q((2*n-1)**2+(n+1)**2,2*n*n)
        assert D==Q(n-1,n**2)
    print(f"Three polynomial positivity certificates, {count} shell inequalities and 300 mode spacings.")


def quadrature(n,R,N):
    """Simpson rule for the log momentum difference. N must be even."""
    assert N>0 and N%2==0
    d=sqrt(2)*(n-1)/(5*n*n)
    j0=1/sqrt(2)
    j1=j0-d

    def integrand(y):
        # r = 1 + sqrt(d) sinh(y) resolves the small gap near r=1.
        t=sqrt(d)*sinh(y)
        r=1+t
        a=t*(2+t)/sqrt(8)
        diff=(j0+j1)*d*(9*r**4/j1**2-2)/8
        b=sqrt(a*a+diff)
        w=3*r/(4*j0)-j0/(2*r)
        l=3*r/(4*j1)+j1/(2*r)
        # Subtract the two logarithms by forming log(1+x).
        # a,b are r times the two absolute speeds.
        numerator=.75*d*(j0+j1)/(j0*j1)+(j0*diff/(a+b)+d*a)/r**2
        return n*sqrt(d)*cosh(y)*log1p(numerator/((w+a/r)*(l+b/r)))

    upper=asinh((R-1)/sqrt(d))
    dy=upper/N
    total=fsum((4 if k%2 else 2)*integrand(k*dy) for k in range(1,N))
    return dy*(integrand(0)+integrand(upper)+total)/3


def comparison():
    for n in (10**4,10**6,10**8,10**12):
        for R in (1.25,2,4):
            result=quadrature(n,R,4096)
            assert abs(result-quadrature(n,R,2048))<1e-9
            leading=(log(n)+log(10*((R-1)/(R+1))**2)+1)/5
            prediction=leading-(2/3)*sqrt(2/(5*n))
            assert abs(result-prediction)<log(n)/n
    print("12 floating-point phase quadratures agree with the three-term expansion within log(n)/n.")


if __name__=='__main__':
    audit()
    comparison()
