"""The 11 and 19 probability designs, direct and reconstructed matrices.

All times are multiples of pi. With --write, update the illustrative tables.
Rounded probabilities in the CSV are for inspection only, not exact certificates.
"""
from collections import OrderedDict
from itertools import combinations
from math import pi, sqrt
from pathlib import Path
import sys
import numpy as np
from return_test import Device, close
from quadratic import adj, dyad

CSV=Path(__file__).with_name("return-schedule.csv")
grid = pi/sqrt(17)


def date(s):
    if s.endswith("/sqrt(17)"):
        return int(s.split("/")[0])*grid
    return {"0":0.,"1/4":pi/4,"1/2":pi/2,"2":2*pi}[s]


def selected(E):
    ell=len(E)-1
    rows=[("A",("0",)), ("A",("2","0"))]
    for q in range(1,2*ell+1):
        for outcome in ("A","B"):
            rows.append((outcome,(f"{q}/sqrt(17)","0")))
    rows.append(("A",("1/4","0","1/4")))
    if ell==3:
        rows += [("A",("1/2","0","1/2")),("A",("1/4","0","1/2")),
                 ("B",("1/4","0","1/2")),("B",("1/2","0","1/4"))]
    return rows


def probabilities(M):
    rows=OrderedDict()
    for name,word in selected(M.E):
        x=list(map(date,word))
        v=M.A(x) if name=="A" else M.B(x)
        rows[name,word]=v
    return rows


def template(E):
    d=len(E)
    g=np.eye(d)[:,0]
    x=np.r_[0.,np.ones(d-1)]/sqrt(d-1)
    y=np.r_[0.,1.,-1.,np.zeros(d-3)]/sqrt(2)
    return Device(E,dyad((g+x)/sqrt(2))+dyad(y))


def from_data(E,rows):
    # Invert up to phase conventions. E are the known target energies.
    ell=len(E)-1
    p=sqrt(rows["A",("0",)])
    close(p*p,rows["A",("2","0")])
    c=np.cos(E[1:]*grid)
    # Chebyshev moments of the real two-return function minus the ground atom.
    mu=[p-p**2]
    for q in range(1,2*ell+1):
        x=(f"{q}/sqrt(17)","0")
        mu.append((p*p+rows["A",x]-rows["B",x])/(2*p)-p*p)
    Q=np.polynomial.Polynomial.fromroots(c)
    f=(Q*Q).convert(kind=np.polynomial.Chebyshev)
    close(f.coef@mu,0.)
    weights=np.linalg.solve(np.polynomial.chebyshev.chebvander(c,ell-1).T,
                            np.array(mu[:ell]))
    assert min(weights)>0
    # One of the same A readings saturates the absolute sine sum.
    q=1 if ell==2 else 3
    s=np.sin(E[1:]*q*grid)
    assert min(s)>0
    amt=rows["A",(f"{q}/sqrt(17)","0")]
    close((weights@abs(s))**2,amt-(mu[q]+p*p)**2)
    # Coordinates are chosen so that Pg has nonnegative entries.
    v=np.r_[p,np.sqrt(weights)]
    P=dyad(v)/p
    g=np.eye(len(E))[:,0]
    Pe=np.eye(len(E))-dyad(g)-dyad(v-p*g)/(p-p*p)
    times=["1/4","1/2"][:ell-1]
    words=np.column_stack([v*np.exp(-1j*E*date(s)) for s in times])
    B=Pe@words
    assert min(np.linalg.svd(B,compute_uv=False))>.02
    gram=np.diag([sqrt(rows["A",(s,"0",s)]) for s in times]).astype(complex)
    for i,j in combinations(range(ell-1),2):
        a,b=times[i],times[j]
        x=(a,"0",b)
        r=rows["A",x]
        # Known amplitudes of (0,b) and (a,0).
        u=np.vdot(words[:,j],v)
        w=np.vdot(v,words[:,i])
        mat=np.array([[u.real,u.imag],[w.real,w.imag]])
        assert abs(np.linalg.det(mat))>1.e-4
        rhs=np.array([abs(u)**2+r-rows["B",x],abs(w)**2+r-rows["B",x[::-1]]])/2
        z=complex(*np.linalg.solve(mat,rhs))
        gram[j,i],gram[i,j]=z,np.conj(z)
    pinv=np.linalg.pinv(B)
    P=P+adj(pinv)@(gram-adj(words)@P@words)@pinv
    return Device(E,P)


def verify():
    rng=np.random.default_rng(449)
    holdout=np.random.default_rng(985)
    lines=["dimension,return_table,first_pi,second_pi,third_pi,probability_approx"]
    for E in map(np.array,([0,1,3],[0,-2,1,3])):
        d=len(E)
        W=np.linalg.qr(rng.normal(size=(d,2))+1j*rng.normal(size=(d,2)))[0]
        for which,M in enumerate((template(E),Device(E,W@adj(W)))):
            rows=probabilities(M)
            assert len(rows)==(11 if d==3 else 19)
            N=from_data(E,rows)
            # Independent reconstruction in the gauge fixed by the overlaps.
            phase=M.P[:,0]/np.abs(M.P[:,0])
            close(N.P,np.diag(phase.conj())@M.P@np.diag(phase))
            for i in range(1,12):
                for x in holdout.normal(size=(12,i)):
                    close(M.z(x),N.z(x))
                    close(M.B(x),N.B(x))
            if which==0:
                for (t,word),v in rows.items():
                    lines.append(",".join((str(d),t,*word,*[""]*(3-len(word)),f"{v:.15g}")))
            print(f"PASS {'QR' if which else 'template'} d={d} with {len(rows)} probabilities.")
    txt="\n".join(lines)+"\n"
    if "--write" in sys.argv:
        CSV.write_text(txt)
    else:
        saved=CSV.read_text().splitlines()
        assert len(saved)==len(lines) and saved[0]==lines[0]
        for x,y in zip(lines[1:],saved[1:],strict=True):
            assert x.rsplit(",",1)[0]==y.rsplit(",",1)[0]
            close(float(x.split(",")[-1]),float(y.split(",")[-1]),2.e-13)


if __name__=="__main__":
    verify()

