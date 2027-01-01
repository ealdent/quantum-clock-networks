# A compact nonatomic counterexample with opposite time orientations

This is an analytic construction for one spatial direction. It satisfies
the scalar tilted identity for both signs of every sufficiently small
real tilt. The compact support avoids \(r=0\) and \(m=0\) uniformly.
The last section gives constant Lorentzian metrics and identifies an
additional probe that fails in three spatial dimensions. The argument
is written mathematics, without a Lean formalization.

## Scalar reduction

Use a center \(c\), radius \(h>0\), and signed rate \(r\ne0\). Set
\(u=rc,\ m=r^2h^2\). Off \([c-h,c+h]\) define
\[
 f_{c,h}(z)=\sqrt{(z-c)^2-h^2},\qquad f_{c,h}(z)\sim z-c
 \quad(z\to\infty).
\]
This fixes the branch, negative on the real line to the left of the
interval. Write \(F=\mathbb E[r f_{c,h}]\).
For small nonzero \(t\) and \(z=1/t\),
\[
 d(t)=r t f_{c,h}(z),\qquad w(t)=r^2 h^2/(t^2 f_{c,h}(z)^2).
\]
Since \(f_{c,h}''=-h^2/f_{c,h}^3\), the identity
\(\mathbb E[d]\,\mathbb E[w/d]=\mathbb E[w]\) follows from
\[
 -F(z)F''(z)=\mathbb E\frac{r^2h^2}{(z-c)^2-h^2}.                       \tag{1}
\]
Continuity gives the identity at \(t=0\). We will use
\[
 \frac{h^2}{(z-c)^2-h^2}
   =\frac h2\int_{c-h}^{c+h}\frac{dx}{(z-x)^2}.                       \tag{2}
\]

## Choose the first moment

Take \(H=1/100,\ B=1+H\). Each of the following groups has a uniform
center on \([-1,1]\).

| Group \(j\) | \(h_j\) | first-moment weight \(p_j\) | \(r_j\) | probability \(p_j/r_j\) |
|---|---:|---:|---:|---:|
| 1 | \(H\) | \(1/32\) | \(1/8\) | \(1/4\) |
| 2 | \(H/64\) | \(31/32\) | \(2\) | \(31/64\) |

Reserve probability \(p_*=17/64\) for a sign-balanced population,
so it will not change the analytic first moment
\[
 F(z)=\sum_j p_j F_j(z),\qquad
 F_j(z)=\frac12\int_{-1}^1 f_{c,h_j}(z)\,dc.
\]
We will realize the missing second moment in (1) with that population.

## The interval density on the left

Let \(F(x+i0)=U(x)+iV(x)\). With
\[
 u_h(y)=\operatorname{sgn}(y)\sqrt{(y^2-h^2)_+},\qquad
 v_h(y)=\sqrt{(h^2-y^2)_+},
\]
\(U_j,V_j\) are the half integrals of \(u_{h_j},v_{h_j}\) over
\([x-1,x+1]\). The functions \(U,V\) are odd and even, respectively.
They are \(C^1\) with locally absolutely continuous first derivatives.
Indeed \(F_j'(z)=(f_{0,h_j}(z+1)-f_{0,h_j}(z-1))/2\). Thus
\(F_j''\) has at worst inverse-square-root singularities at the four
endpoints \(\pm1\pm h_j\), all integrable.

Define
\[
 \lambda(x)=\frac1\pi\int_x^B (UV''+VU'')(s)\,ds
 \quad(-B\le x\le B)
\]
and extend by zero. It is absolutely continuous, even and zero at
both endpoints by oddness of the integrand. Then
\[
 -F(z)F''(z)=\int_{-B}^B\frac{\lambda(x)}{(z-x)^2}\,dx.                \tag{3}
\]
To verify the sign and absence of endpoint terms, put \(R=-FF''\).
It is analytic off the cut, \(O(z^{-2})\) at infinity and obeys
\(R(\bar z)=\overline{R(z)}\). Its upper boundary imaginary part is
\(\pi\lambda'\). Deforming the Cauchy integral to the two sides of
the cut gives \(R(z)=\int_{-B}^B\lambda'(x)/(x-z)\,dx\). The small
arcs around the eight singularities contribute \(O(\sqrt{\epsilon})\)
at radius \(\epsilon\). Integrating by parts proves (3).

## Strict positivity of the missing density

The two chosen groups contribute by (2) the density
\[
 \lambda_0(x)=\sum_j p_j r_j\,\frac{h_j}{4}\,
    \big|[x-h_j,x+h_j]\cap[-1,1]\big|
\]
where vertical bars denote length. We show that
\(L=\lambda-\lambda_0\) is positive throughout \((-B,B)\).

For \(x\ge0\), we have \(V'\le0\) and \(V\ge0\). In fact
\(-V_j'(x)=v_{h_j}(x-1)/2\). Also \(|U'-1|\le H\) because
\(|u_h(y)-y|\le h\). In particular \(U(x)\ge(1-H)x\).
Integrating by parts and using \(V(B)=V'(B)=0\) now gives
\[
 \pi\lambda(x)=-U(x)V'(x)-V(x)U'(x)-2\int_x^B U' V'
 \ \ge\ (1-H)x(-V'(x))+(1-3H)V(x).                                  \tag{4}
\]
For \(0\le x\le1\), the integration interval for \(V_1\) contains
\([0,H]\), giving \(V_1\ge\pi H^2/8\). Hence
\[
 \lambda(x)\ge \frac{97}{25600}H^2
   >\frac{287}{131072}H^2
   =\sum_j\frac{p_j r_j h_j^2}{2}\ \ge\lambda_0(x).
\]
For \(1\le x<B\), let \(y=x-1\). We have
\(v_{h_j}(y)\ge (h_j-y)_+\), so (4) gives
\[
 \lambda(x)\ge\frac{1-H}{2\pi}\sum_j p_j(h_j-y)_+
  >\sum_j\frac{p_j r_j h_j}{4}(h_j-y)_+=\lambda_0(x).
\]
The strict inequality uses \(r_j\le2\), \(h_j\le H\) and \(y<H\).
Evenness completes the proof.

In addition \(L'\) is strictly negative near \(B\) on the interior
side. Indeed \(V_1''(x)=(x-1)/(2\sqrt{H^2-(x-1)^2})\to+\infty\),
\(U(x)>0\) is bounded below there, \(U''\) stays bounded,
and \(\lambda_0'\) is bounded. Thus
\(\lambda'=-(UV''+VU'')/\pi\to-\infty\).
By symmetry \(L'>0\) just inside the left endpoint.

## Completing the mixture with uniform nondegeneracy

Write \(P(x)=\int_{-B}^x(L')_+\), \(N(x)=\int_{-B}^x(-L')_+\).
These are continuous nondecreasing functions with \(P-N=L\) and
\(P(B)=N(B)=J>0\). For \(s\in(0,J)\), let \(b_s,a_s\) be the first
points at which \(P,N\), respectively, reach \(s\). Thus
\(b_s<a_s\), since \(P(a_s)>N(a_s)=s\). Moreover
\[
 L(x)=\int_0^J {\bf1}_{\{b_s\le x<a_s\}}\,ds.                         \tag{5}
\]
Indeed the two endpoint distribution functions are \(P,N\).
This couples equal quantiles. Assigning one interval to
each superlevel set could allow arbitrarily short intervals.

**The lengths have a strictly positive uniform lower bound.** By the
endpoint signs of \(L'\), some \(\eta>0\) satisfies
\(b_s\le B-\eta\) and \(a_s\ge -B+\eta\) for every \(s\).
If lengths tended to zero, compactness would give a common limit
\(x\in[-B+\eta,B-\eta]\) of both endpoints along a subsequence.
Continuity and \(P(b_s)=N(a_s)\) would give \(L(x)=0\), impossible.

Put \(h_s=(a_s-b_s)/2,\ c_s=(a_s+b_s)/2\) and
\(Z=\int_0^J 2/h_s\,ds\in(0,\infty)\). In the remaining population
use the probability element \(p_*\,2\,ds/(Z h_s)\), split equally
between \(r=\pm\sqrt{Z/p_*}\) at \((c_s,h_s)\). Its first moment
vanishes. Its interval weight from (2) is exactly
\[
 \frac{p_*\,2}{Z h_s}\,\frac{Z}{p_*}\,\frac{h_s}{2}\,ds=ds.
\]
Equations (5), (3) and (2) now prove (1). Every endpoint is in
\([-B,B]\), so the desired identity holds for \(|t|<1/B\).

The total probability is one. All \(|r|\) belong to a finite subset of
\((0,\infty)\), and all \(h\) belong to a compact subinterval of
\((0,\infty)\). Taking the closed support in \((r,u,m)=(r,rc,r^2h^2)\)
preserves positive lower bounds on both \(|r|\) and \(m\).
There are no atoms. The two initial groups have uniform centers,
and either added endpoint has an absolutely continuous distribution
under \(ds\), hence no atoms after the bounded reweighting.

## Actual frames and scope

Use a common horizontal jet in coordinates \(T,X,Y,Z_3\), take the
tilt \(T=tX\) and the constant Lorentzian metrics
\[
 g=-dT^2/r^2+(dX-c\,dT)^2/m+dY^2+dZ_3^2 .
\]
Their oriented initial normals are \(r(1,c,0,0)\). Their first
inverse spatial entry is \(m\). The conormal \(dT-t\,dX\) has squared
inverse norm \(-r^2[(1-tc)^2-t^2 h^2]\). Thus the stated \(d,w\)
are the signed conormal speed and tilted inverse spatial reading of
these frames. The uniform bounds give a common open spacelike patch.
Even if a reference normal must come from the family, choosing one
with rate \(r_0\) and center \(c_0\) changes the tilt to
\(t'=r_0t/(1+r_0c_0t)\). The new speed and inverse entry are
\((1+r_0c_0t)d(t')/r_0\) and \(w(t')/(1+r_0c_0t)^2\), respectively,
so the identity persists.

This is a counterexample to scalar rigidity for one tilt direction
with both orientations. It does not satisfy the full three-direction
bracket. In the \(Y\) direction already at zero tilt one would need
\(\mathbb E[r]\mathbb E[1/r]=1\), whereas here the product is
\(1\cdot(2+31/128)=287/128\). All these metrics are flat. The example
uses a continuum of marked constant geometries and both choices of
time orientation, with no evolution or matter input.
