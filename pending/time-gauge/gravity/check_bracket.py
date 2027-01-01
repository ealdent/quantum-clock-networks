#!/usr/bin/env python3
"""Exact local check of arXiv:2106.07595v2 (36)-(38), massless case.
Python 3 and SymPy 1.14.0. Run with python3 check_bracket.py, or
uv run --no-project --with sympy==1.14.0 python check_bracket.py

Each dependent variable has independent radial jets. Take the full variational
derivatives before imposing any field values. In the final check repeat the
calculation using first variations of the smeared functional on a patch.
"""
import sympy as sp

lam = sp.Symbol("lambda", real=True, nonzero=True)
s = sp.Symbol("s",real=True)
r = sp.Symbol("r", positive=True)
rows = {}
for name in ("X", "Y", "phi", "p", "k", "P", "N", "M"):
    row = list(sp.symbols(f"{name}_0:5", real=True))
    if name in ("X", "Y"):
        row[0] = sp.Symbol(name, positive=True)
    rows[name] = row
X, v, z, *_ = rows["X"]
Y, w, *_ = rows["Y"]
phi, u, *_ = rows["phi"]
p, k, P = [rows[name][0] for name in ("p","k","P")]
t = rows["k"][1]
N, N1, N2, *_ = rows["N"]
M, M1, M2, *_ = rows["M"]
next_jet = {a:b for row in rows.values() for a,b in zip(row,row[1:])}
fields = [X,Y,phi,p,k,P]
R = sp.sqrt(X)
d = -v*p + Y*t + u*P
theta = lam*k
A = sp.cos(theta)**2
Q = 1 + (lam*v/(2*Y))**2
U = P**2/(2*R*Y) + X**sp.Rational(3,2)*u**2/(2*Y)
C = R*v*lam*sp.sin(2*theta)/(4*Y**2)
# s=-1 reproduces the final term of (36), s=+1 flips only this term.
h = (-Y/(2*R)*(1+sp.sin(theta)**2/lam**2)
     - R*p*sp.sin(2*theta)/lam*Q
     + (v**2/(8*R*Y) - R*v*w/(2*Y**2) + R*z/(2*Y) + U)*A
     + s*C*u*P)
S = X*A*Q/Y**2
W = N*M1-N1*M

def dr(expr):
    """Total radial derivative, including lapse derivatives."""
    extra = expr.free_symbols.difference(next_jet,{s,lam})
    if extra:
        raise ValueError(f"Unaccounted jet(s) {extra}")
    return sum((sp.diff(expr,a)*next_jet[a] for a in expr.free_symbols
                if a in next_jet),sp.S.Zero)

def variational(density):
    out = {}
    for name in ("X","Y","phi","p","k","P"):
        row = rows[name]
        result = sp.S.Zero
        for order,j in enumerate(row):
            if not density.has(j):
                continue
            term = sp.diff(density,j)
            for _ in range(order):
                term = -dr(term)
            result += term
        out[row[0]] = result
    return out

def pb(F,G,matter_sign=1):
    # {p,X}={k,Y}={phi,P}=+delta.
    return (F[p]*G[X]-F[X]*G[p]+F[k]*G[Y]-F[Y]*G[k]
            +matter_sign*(F[phi]*G[P]-F[P]*G[phi]))

def eq(lhs,rhs,label):
    """Exact reduction to a trigonometric polynomial identity."""
    num = sp.together(sp.expand_trig(lhs-rhs)).as_numer_denom()[0]
    sn,cs = sp.symbols("sn cs", real=True)
    num = num.xreplace({sp.sin(theta):sn, sp.cos(theta):cs})
    num = sp.expand(num)
    if num.has(sn,cs):
        num = sp.rem(num,sn**2 + cs**2 - 1,sn)
    remainder = sp.factor(num)
    if remainder != 0:
        raise AssertionError(f"{label}: numerator remainder {remainder}")
    print("PASS",label)

def coefficient(density,matter_sign=1):
    """Obtain the W and W' coefficients from the *raw* two-lapse bracket."""
    F = variational(N*density)
    G = variational(M*density)
    raw = pb(F,G,matter_sign)
    a = sp.diff(raw,N,M1)
    b = sp.diff(raw,N,M2)
    eq(raw,a*W+b*dr(W),"full antisymmetrization, including N'' and M''")
    return a-dr(b),a,b

# Verify the signs in (2)-(4) by their action on all six fields.
diff_gen = variational(N*d)
actual = [pb(variational(f),diff_gen) for f in fields]
expected = [N*v, dr(N*Y), N*u, dr(N*p), N*t, dr(N*P)]
for f,got,want in zip(fields,actual,expected):
    eq(got,want,f"diffeomorphism action on {f}")

B,a,b = coefficient(h)
c = sp.diff(h,z)
hp = sp.diff(h,p)
eq(B,hp*(dr(c)-sp.diff(h,v))-c*dr(hp)-sp.diff(h,k)*sp.diff(h,w)
   +sp.diff(h,u)*sp.diff(h,P),"independent compact variational formula")
J = X/Y**2*(A*(1-A)+A**2*(Q-1))
eq(B-S*d,(s-1)*(2*A*C*U+J*u*P)+(s**2-1)*C**2*u*P,
   "general cross coefficient s")
f, g, alpha = sp.sin(theta)/lam, sp.cos(theta), v/(2*Y)
Delta = -2*lam**2*X/Y**2*A*(f*P+alpha*g*X*u)*(f*u+alpha*g*P/X)
eq(B.subs(s,-1)-S*d,Delta,"printed (36) minus RHS of (37), factorized")
eq(B.subs(s,1),S*d,"sign flip gives (37) for arbitrary fields")
eq(B.subs({P:0,u:0}),S*(-v*p+Y*t),"vacuum sector")
eq(sp.limit(B,lam,0),X*d/Y**2,"classical limit (8c)")
eq(sp.limit(Delta/lam**2,lam,0),
   -2*X/Y**2*(k*P+alpha*X*u)*(k*u+alpha*P/X),"first correction in lambda^2")
eq(B.subs(s,1)/(1+lam**2),S*d/(1+lam**2),"thesis normalization (2.105b)-(2.107)")

# Only simultaneous changes of both the matter Poisson convention and the
# scalar term in D make the minus cross term consistent.
B_reversed,_,_ = coefficient(h.subs(s,-1),matter_sign=-1)
eq(B_reversed,S*(-v*p+Y*t-u*P),"alternate convention requires reversing matter in D as well")
eq(B.subs({P:0,u:0,k:sp.pi/(2*lam)}),0,"vacuum at beta=0")
eq(B.subs(k,sp.pi/(2*lam)),0,"all matter data at beta=0")

# Direct substitution from (42) into (5)-(6) at constant lambda.
# Domain g != 0 for this route. Keep the K_phi' produced by (Y/g)'.
Yt = Y/g
Ht = (-Yt*(1+f**2)/(2*R)-2*R*p*f+v**2/(8*R*Yt)
      -R*v*dr(Yt)/(2*Yt**2)+R*z/(2*Yt)
      +P**2/(2*R*Yt)+X**sp.Rational(3,2)*u**2/(2*Yt))
eq(-v*p+Yt*dr(f)+u*P,d,"(42) preserves (4)")
eq(g*(Ht-R*v*sp.diff(f,k,2)*d/(2*Y**2)),h.subs(s,1),
   "v2 (44) yields positive scalar cross term")
eq(g*(Ht+R*v*sp.diff(f,k,2)*d/(2*Y**2))-h.subs(s,-1),
   -2*C*(-v*p+Y*t),"opposite recombination sign versus (36)")

# Constraint-satisfying patch and second, off-shell check.
def patch(Xval,kval,Pval,phi_expr):
    env = {lam:1}
    for name,expr in zip(("X","Y","phi","p","k","P"),
                         (Xval,1,phi_expr,0,kval,Pval)):
        for j,sym in enumerate(rows[name]):
            env[sym] = sp.diff(sp.sympify(expr),r,j)
    return env
on = patch(r,sp.pi/4,sp.sqrt(11)/2,0)
off = patch(1,sp.pi/4,1,r)
eq(d.subs(on),0,"D=0 on patch")
eq(h.subs(on),0,"H=0 on patch for either sign")
eq(a.subs(on).subs(s,-1),-1,"raw coefficient of W on patch")
eq(b.subs(on),-5*r/16,"raw coefficient of W' on patch")
eq(B.subs(on).subs(s,-1),-sp.Rational(11,16),"on patch, B=-11/16")
eq(B.subs(off).subs(s,-1),0,"constant triads, printed B=0")
eq((S*d).subs(off),sp.Rational(1,2),"constant triads, predicted B=1/2")

# Interchange pure momentum and pure gradient data, X*phi'=sqrt(11)/2.
gradient = patch(r,sp.pi/4,0,sp.sqrt(11)*sp.log(r)/2)
eq(d.subs(gradient),0,"D=0 on gradient patch")
eq(h.subs(gradient),0,"H=0 on gradient patch")
eq(B.subs(gradient).subs(s,-1),-sp.Rational(11,16),"pure gradient B=-11/16")

# A family for arbitrarily small nonzero lambda and fixed k (away from cos=0).
family = patch(r,k,P,0)
del family[lam]
p2value = (1+f**2)/A-sp.Rational(1,4)
eq(h.subs(family).subs(P**2,p2value),0,"constraint-satisfying family at fixed k")
eq(d.subs(family),0,"D=0 in fixed-k family")
family_residual = B.subs(family).subs(s,-1).expand().subs(P**2,p2value)
eq(family_residual,-A*lam*sp.sin(2*theta)*p2value/2,"fixed-k family residual")
eq(sp.limit(family_residual/lam**2,lam,0),-k*(k**2+sp.Rational(3,4)),
   "fixed-k family has a nonzero leading correction for k != 0")

# A second route. Use the explicit Hamiltonian flow of H[m] at the first patch.
# No abstract radial jets, bracket helper, or coefficient formula in this part.
# Taking d/dtau of H[n] on this path equals {H[n],H[m]} at tau=0.
tau = sp.Symbol("tau",real=True)
m = sp.Function("m")(r)
R0,P0 = sp.sqrt(r),sp.sqrt(11)/2
X0 = r+tau*5*R0*m/4
Y0 = 1+tau*2*m/R0
p0 = tau*sp.diff(R0*sp.diff(m,r)/4,r)
k0 = sp.pi/4+tau*(-3*m/(2*R0)+sp.diff(R0*m/4,r))
phi0 = tau*m*P0/(2*R0)
P1 = P0+tau*sp.diff(s*P0*R0*m/4,r)
Xp,Yp,phip = [sp.diff(q,r) for q in (X0,Y0,phi0)]
Hpath = (-Y0*(1+sp.sin(k0)**2)/(2*sp.sqrt(X0))
         -sp.sqrt(X0)*p0*sp.sin(2*k0)*(1+(Xp/(2*Y0))**2)
         +sp.cos(k0)**2*(Xp**2/(8*sp.sqrt(X0)*Y0)
              -sp.sqrt(X0)*Xp*Yp/(2*Y0**2)+sp.sqrt(X0)*sp.diff(Xp,r)/(2*Y0)
              +P1**2/(2*sp.sqrt(X0)*Y0)+X0**sp.Rational(3,2)*phip**2/(2*Y0))
         +s*sp.sqrt(X0)*Xp*phip*P1*sp.sin(2*k0)/(4*Y0**2))
variation = sp.simplify(sp.diff(Hpath,tau).subs(tau,0))
eq(variation,sp.Rational(11,16)*(s-1)*sp.diff(m,r),
   "direct first variation along H[m] flow")
npoly = (r-1)**3*(2-r)**3
mppoly = r*npoly
bracket_poly = sp.integrate(npoly*variation.subs({s:-1,m:mppoly}).doit(),(r,1,2))
eq(bracket_poly,-sp.Rational(1,17472),"smeared polynomial test, -1/17472")
print("All exact checks passed.")
