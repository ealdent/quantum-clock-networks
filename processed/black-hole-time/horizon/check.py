"""Undated finite examples. Use Python 3.10+ with assertions enabled."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def add(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]


def scale(c,a):
    return [[c*x for x in r] for r in a]


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(r[k] for k,r in enumerate(a))


I = [[1,0],[0,1]]


def reflections():
    for n in range(-8,9):
        t=F(n,8)
        x,z=2*t/(1+t*t),(1-t*t)/(1+t*t)
        V=[[z,x],[x,-z]]
        assert mul(V,V)==I
        P,Q=[scale(F(1,2),add(I,scale(sign,V))) for sign in [1,-1]]
        assert mul(P,P)==P and mul(Q,Q)==Q
        yield x,z,V,P,Q


def selector():
    # X = V A with positive A. The two orthogonal eigenspaces of V
    # attain trace(A), including cases where V does not commute with A.
    cases=0
    for _,_,V,P,Q in reflections():
        for j in range(-3,4):
            A=[[5,j],[j,2]]
            assert 10>j*j
            X=mul(V,A)
            val=sum(abs(trace(mul(E,X))) for E in (P,Q))
            assert val==trace(A)
            pinned=abs(X[0][0])+abs(X[1][1])
            assert pinned<=val
            cases+=1
    print(cases,"polar-optimum examples with rational reflection axes.")


def tilted():
    cases=0
    for k in range(21):
        p=F(k,20)
        R=[[1-p,0],[0,p]]
        for x,z,V,P,Q in reflections():
            collapse=add(mul(mul(P,R),P),mul(mul(Q,R),Q))
            random=scale(F(1,2),add(R,mul(mul(V,R),V)))
            assert collapse==random
            assert collapse[0][1]==(1-2*p)*x*z/2
            assert abs(collapse[0][1])<=abs(1-2*p)/4
            cases+=1
        # The balanced reflection is V/sqrt(2), so its conjugation
        # involves only the rational normalization 1/2.
        V=[[1,1],[1,-1]]
        best=scale(F(1,2),add(R,scale(F(1,2),mul(mul(V,R),V))))
        assert abs(best[0][1])==abs(1-2*p)/4
    print(cases,"tilted dephasings matched mixed-meter control, plus 21 optimal cases.")


def copies():
    examples=classes=0
    # Photon-like truncated ladders and distinguished binary modes.
    for d,m in product(range(2,6),range(1,7)):
        counted=Counter(sum(word) for word in product(range(d),repeat=m))
        assert set(counted)==set(range(m*(d-1)+1))
        for x in [F(1,9),F(1,4),F(1,2),F(1)]:
            Z=sum(x**i for i in range(d))
            total=gap=F(0)
            for k,r in counted.items():
                w=x**k/Z**m
                total+=w*r
                gap+=w*(r-1)
                classes+=1
                if r<=8:
                    # Difference of coherent and classical blocks, tested
                    # by a projection on the single flat direction.
                    D=[[w*(i!=j) for i in range(r)] for j in range(r)]
                    T=[[F(1,r)]*r for _ in range(r)]
                    assert mul(T,T)==T and trace(mul(T,D))==w*(r-1)
                    assert mul(T,D)==scale(w*(r-1),T)
            assert total==1
            assert gap==1-sum(x**k for k in range(m*(d-1)+1))/Z**m
            if m==1:
                assert gap==0
            if d==2:
                p=x/(1+x)
                assert gap==1-sum(p**k*(1-p)**(m-k) for k in range(m+1))
                if m==2:
                    assert gap==p*(1-p)
            if x==1:
                assert gap==1-F(m*(d-1)+1,d**m)
            examples+=1
    print(examples,"thermal-shell comparisons,",classes,"energy blocks, all sharp gains matched.")


def two_modes():
    # Equal-energy middle configurations 01 and 10. Independent
    # occupation collapse removes their coherence c^2, mass collapse keeps it.
    cases=0
    for n in range(1,10):
        p=F(n,10)
        for j in range(0,11):
            c=F(j,20)
            if c*c>p*(1-p):
                continue
            R=[[1-p,c],[c,p]]
            bits=list(product(range(2),repeat=2))
            D=[[R[i][k]*R[j][l]*int(i+j==k+l and (i,j)!=(k,l))
                for k,l in bits] for i,j in bits]
            assert D[1][2]==D[2][1]==c*c
            T=[[F(int(a in (1,2) and b in (1,2)),2) for b in range(4)]
               for a in range(4)]
            assert trace(mul(T,D))==c*c
            assert sum(abs(x) for row in D for x in row)==2*c*c
            cases+=1
    print(cases,"two-mode mixed-state tests. The detectable distance equals |c| squared.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    selector()
    tilted()
    copies()
    two_modes()
