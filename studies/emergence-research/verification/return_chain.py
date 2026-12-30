"""Physical all-yes device, boundary inversion and transport for the same chains.

Run at high precision because a late layer is reached with a small amplitude.
No comparison of eigenphases near zero by extrapolating finite differences.
"""
from math import factorial
import mpmath as mp
import numpy as np
from scipy.linalg import expm
from harmonics import check

if not __debug__:
    raise RuntimeError("Use Python without -O")

mp.mp.dps=110
real,pi,sqrt=mp.mpf,mp.pi,mp.sqrt
exp,cos,sin=mp.exp,mp.cos,mp.sin
tau=pi/sqrt(17)


def near(a,b,eps='1e-55'):
    assert abs(a-b)<real(eps),(a,b,abs(a-b))


def physical(E,L):
    """One row per energy. One column per yes vector. Includes a terminal."""
    d=len(E)
    H=[0]
    u=mp.matrix(2*d,d)
    u[0,0]=1/sqrt(2)
    for j,(e,l) in enumerate(zip(E,L)):
        if j+1==d:
            assert abs(l)==1
            H.append(e*l)
            u[2*j+1,j]=1/sqrt(2)
        else:
            H.extend([e,-e])
            a,b=sqrt(1+l)/2,sqrt(1-l)/2
            u[2*j+1,j],u[2*j+2,j]=a,b
            u[2*j+1,j+1],u[2*j+2,j+1]=1j*b,-1j*a
    near(mp.norm(u.H*u-mp.eye(d)),0)
    return H,u


def born(model,steps):
    # Act on the full state, in laboratory coordinates.
    H,u=model
    P=u*u.H
    v=mp.eye(len(H))[:,0]
    t=0
    for delta in [0]+steps:
        t+=delta
        V=mp.diag([exp(-1j*t*e) for e in H])
        v=V*(P*(V.H*v))
    return abs(v[0])**2


def known_D(E,L,t):
    """Known block including j with f_j set to zero. len(E)=j-1."""
    k=len(E)
    D=mp.matrix(k+1)
    prev=real(1)
    for i,(n,l) in enumerate(zip(E,L)):
        f=cos(n*t)-1j*l*sin(n*t)
        D[i,i]=(prev.conjugate()+f)/2
        D[i,i+1]=sqrt(1-l*l)*sin(n*t)/2
        D[i+1,i]=-D[i,i+1]
        prev=f
    D[k,k]=prev.conjugate()/2
    return D


def data(E,L,q,t):
    l=len(E)
    D=known_D(E,L,q)
    dl=D**l
    k=(dl*known_D(E,L,t)*dl)[0,0]
    b=mp.fprod(D[i,i+1] for i in range(l))
    B=(-1)**l*b*b/2
    K0=(dl[:l,:l]*dl[:l,:l])[0,0]
    near(dl[0,l],b)
    near(dl[l,0],(-1)**l*b)
    return k,B,K0


def choose(E,L,t):
    q=real(1)/(4*max(E))
    while q>real('1e-10'):
        both=[data(E,L,r,t) for r in [q,2*q]]
        M=mp.matrix([[k.real,k.imag] for k,_,_ in both])
        B=mp.matrix([b for _,b,_ in both])
        if (mp.norm(M**-1*B)<real('.4') and
                both[0][2].real>4*abs(B[0]) and B[0]!=0):
            return q,M,B,both[0][2]
        q/=2
    raise AssertionError('step choice failed')


def solve_pair(M,B,rhs):
    # 2x = M^-1 rhs - M^-1 B * norm(x)^2.
    u,v=M**-1*rhs/2,M**-1*B/2
    # Substitute t=norm(x)^2. Small root via a cancellation-free formula.
    beta=1+2*mp.fdot(u,v)
    norm2=2*mp.fdot(u,u)/(beta+sqrt(beta**2-4*mp.fdot(u,u)*mp.fdot(v,v)))
    x=u-v*norm2
    return x[0]+1j*x[1]


def boundary(model,E,L):
    l=len(L)
    q,M,B,K0=choose(E,L,2*pi)
    obs=4*born(model,[q]*(2*l))
    # K0 + 4 B p, taking the root with positive real part.
    p=(sqrt(obs-K0.imag**2)-K0.real)/(4*B[0])
    return p


def layer(model,E,L):
    l=len(L)
    near(boundary(model,E,L),real('.5'))
    values=[]
    for t in [2*pi,tau,2*tau]:
        q,M,B,_=choose(E,L,t)
        obs=mp.matrix([4*born(model,[r]*l+[t]+[r]*l) for r in [q,2*q]])
        rhs=mp.matrix([(obs[i]-mp.fdot(M[i,:],M[i,:]))/B[i] for i in range(2)])
        values.append(solve_pair(M,B,rhs))
    a,b,c=values
    near(a,1)
    near(c.real,2*b.real**2-1)
    n=next(j for j in range(1,100) if abs(cos(j*tau)-b.real)<real('1e-56'))
    return n,-b.imag/sin(n*tau)


def recover(E,L):
    m=physical(E,L)
    near(born(m,[]),real('.25'))
    near(born(m,[pi]),0)
    for t in [tau,2*tau]:
        near(4*(born(m,[t])-born(m,[t+pi])),cos(t))
    l=sqrt(16*born(m,[tau])-(1+cos(tau))**2)/sin(tau)
    near(l,L[0])
    frequencies,weights=[1],[l]
    for i in range(1,len(E)):
        n,l=layer(m,frequencies,weights)
        assert n==E[i]
        near(l,L[i])
        frequencies.append(n)
        weights.append(l)
    near(abs(weights[-1]),1)
    print('PASS',7*len(E)-1,'probabilities. Recovered',frequencies,
          [float(l) for l in weights])


def nonorthogonal():
    # The new y is not necessarily entirely swapped with an orthogonal vector.
    for p in [real(0),real('.17'),real('.5'),real('.89'),real(1)]:
        E,L=[1,3],[real('.53'),real('-.23')]
        H,u=physical(E+[7],L+[1])
        y=mp.matrix(len(H),1)
        y[3],y[4]=1j*sqrt((1-L[1])/2),-1j*sqrt((1+L[1])/2)
        u[:,2]=sqrt(p)*y+sqrt(1-p)*mp.eye(len(H))[:,5]
        near(boundary((H,u),E,L),p)
    print('PASS unknown boundary overlap p from 0 through 1.')


def transport(E,L):
    d=len(E)
    Dstar=mp.fprod(real(e)**2*(1-l*l)/4 for e,l in zip(E[:-1],L[:-1]))
    pairs=[]
    for sign in [1,-1]:
        vals=L[:-1]+[real(sign)]
        H,u=physical(E,vals)
        h=u.H*mp.diag(H)*u
        # Recover the original frequencies and signs from matrix entries.
        r=0
        for j in range(d):
            r+=2*h[j,j].real
            beta=abs(h[j,j+1]) if j+1<d else 0
            n=sqrt(r*r+4*beta*beta)
            near(n,E[j])
            near(r/n,vals[j])
        m=[(h**k)[0,0] for k in range(2*d+1)]
        pairs.append(m)
    for k,(x,y) in enumerate(zip(*pairs)):
        near(x-y,Dstar*E[-1] if k==2*d-1 else 0)
    def prob(m,k):
        return sum((-1j)**a*1j**(k-a)*m[a]*m[k-a]/factorial(a)/factorial(k-a)
                   for a in range(k+1))
    for k in range(2*d+1):
        expected=((-1)**(d+1)*L[0]*E[-1]*Dstar/factorial(2*d-1) if k==2*d else 0)
        near(prob(pairs[0],k)-prob(pairs[1],k),expected)


def loop():
    t=2*np.pi
    exact=[]
    for sign in [1,-1]:
        H,u=physical([1,6],[real(1)/6,sign])
        H=np.asarray(H,dtype=float)
        u=np.array(u.tolist(),dtype=complex)
        h=u.conj().T@np.diag(H)@u
        S=abs(expm(-1j*t*h)[0,0])**2
        exact.append(S)
        errors=[]
        for m in [256,1024,4096,16384]:
            step=u.conj().T@np.diag(np.exp(-1j*t*H/m))@u
            error=abs(abs(np.linalg.matrix_power(step,m)[0,0])**2-S)
            errors.append(error)
            assert error<=2*36*t*t/m
        assert errors[0]>errors[-1]*20
        print('terminal sign',sign,' S(2pi) %.12f'%S,' finite-step errors',
              ['%.5g'%x for x in errors])
    check(exact[0],1.)
    check(exact[0]-exact[1],35*np.sin(np.pi*np.sqrt(11))**2/396)


if __name__=='__main__':
    nonorthogonal()
    for E,L in [
            ([1,6],[real(1)/6,-1]),
            ([1,2,3,4],[real(1)/3,real(0),-real(1)/3,1]),
            ([1,2,3,4,1],[real(1)/3,real(0),-real(1)/3,-real(1)/3,1]),
            ([1,1,2,2,5,1,7],[real('.45'),real('.08'),real('-.2'),real('.7'),
                                real('-.65'),real('.122'),-1])]:
        recover(E,L)
        transport(E,L)
    print('PASS Jacobi inverse, last-site and survival coefficients.')
    loop()

