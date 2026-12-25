# Can the ring hover, return repeatedly, or amplify a tiny splitting?

**For a black hole inside the ring, ordinary pressure rules out hovering and limits any exterior trajectory to at most two monotone passes.** This holds even arbitrarily close to the critical action, where the derivative of the radial momentum can diverge. A sufficiently negative interior mass admits a qualitatively different result. With a regular anti-de Sitter center there can be an infinite-length approach to a static radius, or a genuinely oscillatory causal fluid. The would-be outer horizon is then excised.

There is a second distinction. Finite total spectral width at fixed Planck constant does not imply a uniform bound on the number of relative phase rotations as Planck's constant decreases. For an action gap proportional to that constant we find three sharp rates, logarithmic, quarter-power and half-power. These are statements about phase variation in the reduced model. Reaching these rates does not itself produce a counter, an unlimited stock of fresh memories or a way to access the absolute phase.

## 1. Quantitative exclusion of stalls

Use the [previous shell conventions](../../jt-memory/shell/README.md) with exterior and interior dimensionless mass parameters $b>m$, $b>0$, curvature radius one, $\Delta=b-m$, $B=(b+m)/2$. Work on a smooth connected timelike exterior component $r>\sqrt b$ with positive, outward normal derivatives of the radius. Let $s$ denote invariant worldline length as a local coordinate on the solution. Its orientation is arbitrary. Write $v=dr/ds$, $a=d^2r/ds^2$,
$$
l=\sqrt{v^2+r^2-m},\quad w=\sqrt{v^2+r^2-b},\quad
l-w=\frac{j}{r},\qquad q=\frac{p}{\rho}.
$$
Here $\rho>0$ and $p$ are the proper surface density and pressure. The radial acceleration equation is
$$
r(a+r)(1/l-1/w)=-q(l-w).
$$
This follows from the two components of extrinsic curvature with a common normal, $K^s_s=(a+r)/\beta$ and $K^\varphi_\varphi=\beta/r$ for either $\beta=l,w$. See [Mann, Oh and Park, Eqs. (2.10)–(2.17)](https://arxiv.org/pdf/0812.2297#page=6). We use the acceleration equation at zero speed as well. Differentiating a first integral and dividing by $v$ there would miss the constraint. The assumptions exclude angular flux, collisions and external impulses.

Since $l>w>0$, the exact identities are
$$
r a+r^2=q l w,\qquad
r a-v^2=-B-(l-w)^2/2-(1-q)l w .
$$
In particular **only the upper pressure bound $p\le\rho$ is needed**. For $B\ge0$ the logarithm of the radius has negative second derivative and $z=1/r$ has positive second derivative. This gives at most one zero of the radial velocity, necessarily a strict maximum of $r$. Thus any bound on the integrated spectral diameter over the full exterior applies at most twice for regular monotone segments. This counting statement assumes that a quantum turning-point matching is not itself being used as an additional unbounded channel. It is a classical restriction on the trajectories, not a quantization of the turn.

There is no bounded infinite-length end. On a segment with $\sqrt b<r\le R$,
$$
z''=\frac{2v^2-r a}{r^3}\ \ge\
k=\frac{B+\min(1,\Delta^2/[8(1+R^2)])}{R^3}>0 .
$$
Indeed for $v^2<1$ use $(l+w)^2\le4(1+R^2)$ and $(l+w)(l-w)=\Delta$. Otherwise use $v^2\ge1$. Convexity of $z(s)-ks^2/2$ at the midpoint of any segment of length $L$ gives
$$
kL^2\le8/\sqrt b.
$$
This includes $B=0$. An infinite exterior end must go to unbounded radius. The argument makes no assumption that the equation of state or the observer's prior data are analytic. It also holds piecewise if the velocity is continuous and the same lower curvature bound holds between joins.

## 2. Sharpness at negative mean mass

At rest, an equilibrium or minimum radius requires
$$
q\ge q_0(r)=\frac{r^2}{\sqrt{(r^2-m)(r^2-b)}},
\qquad (m+b)r^2\le mb .
$$
The second inequality uses $q\le1$. If $B<0$, for sufficiently large $r$ one has $0<q_0<1$ and $0<r q_0'<q_0$, by expanding $q_0=1+B/r^2+O(r^{-4})$. These are strict inequalities on a large fixed compact interval $[R,R+1]$.

To construct a material law set $V(r)=\lambda(r-R)(R+1-r)$ and
$$
\kappa M(r)=\sqrt{r^2-m+V(r)}-\sqrt{r^2-b+V(r)},\qquad \kappa=4G_3 .
$$
Here $M$ is total rest energy. This is a fixed function of radius and is positive. The unsquared shell equation implies $v^2=V(r)$ by strict monotonicity of the difference of roots in $v^2$. The force equation is obeyed with
$$
q(r)=-r M'(r)/M(r)=\frac{r(r+V'/2)}{\sqrt{(r^2-m+V)(r^2-b+V)}} .
$$
For all sufficiently small $\lambda>0$ the two strict inequalities persist by compactness. The density $M/(2\pi r)$ decreases strictly, so pressure is a function of density on this interval. The barotropic sound-speed test gives
$$
0<\frac{dp}{d\rho}=q-\frac{rq'}{1+q}<1.
$$
This realizes a returning ring, locally satisfying the dominant energy and subluminal sound-speed conditions. It does not establish stability against arbitrary perturbations of the sheet shape. No radial drive is prescribed. The orbit $r=R+(1+\cos(\sqrt\lambda\,s))/2$ is a solution of the resulting equations, with arbitrary origin and either orientation. At the same radius and momentum sign there is no built-in lap index. For a repeated finite-dimensional unitary, the [compact recurrence obstruction](../../jt-classical/rigidity/README.md) still applies.

**Fully explicit case.** For $m=-1,b=1/2,R=2,\lambda=1/100$ set $U=r^2+V$, $D=(U+1)(U-1/2)$, $N=rU'/2$, $E=2N'D-ND'$. The three polynomials $D-N^2,E,2DN-rE$ have positive constant terms and nonnegative other coefficients in $r-2$. With $q=N/\sqrt D$, they certify the inequalities above. The interior has the regular anti-de Sitter mass. The shell radius stays above the formal horizon of the outer metric and the outer vacuum begins only at the shell. This is not a counterexample with a black hole inside.

## 3. Sharp small-gap classification

Fix $m,b$. Consider monotone exterior arcs, including the possibility of limiting endpoints. For a positive action $j$ at radius $r$ put
$$
D_r(j)=(rv)^2=\frac{\Delta^2 r^4}{4j^2}-r^4+Br^2+\frac{j^2}4,\qquad
k(r)=r(\sqrt{r^2-m}-\sqrt{r^2-b}).
$$
The unsquared junction gives $0<j\le k(r)$, with $D_r(k(r))=0$. In the first-order radial quantization the phase difference per unit radius between extremal small and large action eigenvalues $j_1,j_2$ is $\epsilon^{-1}\int_{j_1}^{j_2}dj/\sqrt{D_r(j)}$ with $\epsilon=\kappa\hbar$. This is the finite difference of the radial momentum. A common radial phase drops out.

Let $F(\delta)$ be the supremum of the integral of this spectral diameter **multiplied by $\epsilon$**, over one common monotone arc and channel laws obeying $0\le j_2-j_1\le\delta$. Assume the pressure upper bound on each channel, or directly that the upper envelope $j_2(r)$ is nondecreasing. This follows for conserved barotropic shells from $j'=8\pi G_3 r(\rho-p)$, and for a maximum over nondecreasing branches. There is no costless derivative connection. When the eigenbasis is fixed the integrated diameter is an attainable relative phase of two modes. Without a fixed eigenbasis it is an upper bound on transport up to overall phase. The result is
$$
\boxed{
F(\delta)=
\begin{cases}
\dfrac{\delta}{2\sqrt B}\log(1/\delta)+O(\delta) & B>0,\\
\Theta(\delta^{3/4}) & B=0,\\
\Theta(\sqrt\delta) & B<0.
\end{cases}}
$$
The big-O and two-sided bounds concern $\delta\downarrow0$ at fixed geometry. The arcs and the constitutive laws may vary in the supremum. Neither the exact fixed-gap dynamics of a generic observer nor its available number of independent records is determined by this supremum.

**Uniform bound, all three cases.** The slope at rest,
$$
K(r)=-D_r'(k(r))=\frac{2r^2\sqrt{(r^2-m)(r^2-b)}}{k(r)},
$$
is positive. The prime here means the action derivative. Convexity gives $D_r(j)\ge K(r)(k(r)-j)$, so the local integral over any gap at most $\delta$ is at most $2\sqrt{\delta/K(r)}$. The factor $K^{-1/2}$ is $O((r-\sqrt b)^{-1/4})$ near the horizon and $O(r^{-2})$ at infinity. Thus the full bound is finite, including either endpoint. For $B<0$ it is sharp in exponent. On the compact interval of Section 2 use $j_2=k(r)-\delta$, $j_1=k(r)-2\delta$. The strict fluid inequalities persist for small $\delta$ by smooth dependence. Both velocities are nonzero. Since $-D_r'$ is bounded above near this graph, the integral is bounded below by a positive constant times $\sqrt\delta$. No exact common static clock is used.

**Positive and zero mean mass.** Suppose $B\ge0$ and the common arc extends to a largest radius $R$. If the end is open, first work up to any finite truncation. Then $j_i(r)\le k(R)$ by monotonicity. The rest actions satisfy $k(R)\ge\Delta/2$ and $k(R)\le k(r)$ for $r\le R$. For the first inequality use $\sqrt{R^2-m}+\sqrt{R^2-b}\le 2R$ and rationalize the difference. For the second, $k'(r)$ has the sign of $1-q_0(r)<0$. Since $D_r$ decreases in action on the physical interval,
$$
D_r(j)\ge D_r(k(R))
= B r^2(1-r^2/R^2)+\frac{k(R)^2}{4}(1-r^4/R^4).
$$
For $B>0$ integrate the first term's inverse square root times $\delta$ up to $M=\min(R,\delta^{-1/2})$. The integral of $1/[r\sqrt{1-r^2/R^2}]$ from $\sqrt b$ to $M$ is at most $\log(2 M/\sqrt b)$. The uniform large-radius bound beyond $M$ costs $O(\delta)$ if this part is present. For $B=0$ take $M=\min(R,\delta^{-1/4})$ and use the second term. The integral of $(1-r^4/R^4)^{-1/2}$ up to $M$ is at most $\pi M/2$ by comparison with $(1-r^2/M^2)^{-1/2}$. This and the uniform tail both cost $O(\delta^{3/4})$.

**Matching lower bounds.** Take two free conformal actions $j_2=\Delta/2$ and $j_1=j_2-\delta$ with $p=\rho$. For $\delta\le\Delta/4$ the whole strip has
$$
D_r(j)\le Br^2+\Delta^2/16+(16/\Delta)\delta r^4 .
$$
The positive-mass lower bound follows by integrating on $[r_0,\delta^{-1/2}]$ with fixed $r_0>\sqrt b$. Divide by $Br^2$ and use $(1+t)^{-1/2}\ge1-t/2$. The error from $O(r^{-2}+\delta r^2)$ integrates against $dr/r$ to $O(1)$. For $B=0$ the displayed upper bound stays bounded on $[r_0,\delta^{-1/4}]$, proving the other match. In particular, for gap comparable to $\epsilon$ the greatest phase growth is logarithmic, $\epsilon^{-1/4}$ or $\epsilon^{-1/2}$ respectively.


### Leading coefficients at and below the threshold

The two power laws also have sharp constants. The following statements use only the upper pressure bound in the supremum.

**At $B=0$.** Put $C=\Delta^2/16$ and $A=4/\Delta$. Then
$$
\lim_{\delta\downarrow0}\frac{F(\delta)}{\delta^{3/4}}
=\int_0^\infty\int_0^1\frac{dy\,dx}{\sqrt{C+A y x^4}}
=\frac43(4/\Delta)^{1/4}\int_0^\infty\frac{dx}{\sqrt{1+x^4}} .
$$
For the lower bound take $j_2=\Delta/2$, $j_1=j_2-\delta$ and the entire exterior, substitute $r=\delta^{-1/4}x$, $j=j_2-\delta y$, and use Fatou's lemma on the nonnegative integrand, extended by zero for $r\le\sqrt b$. For the upper bound, any fixed inner interval through radius $L$ contributes $O(\delta L)$ by the turn envelope. Beyond $L$, replacing the action interval by $[k(R)-\delta,k(R)]$ increases the integral. Since $k(R)\to\Delta/2$ as $R\to\infty$, for any $0<\eta<A$ take $L$ large enough that for $R\ge r\ge L$,
$$
-D'_r(k(R))=\frac{\Delta^2 r^4}{2 k(R)^3}-\frac{k(R)}2\ge(A-\eta)r^4.
$$
Thus $D_r(k(R)-u)\ge C(1-r^4/R^4)+(A-\eta)u r^4$. Use
$h=r/(1-r^4/R^4)^{1/4}$. The inverse square root of this lower bound times $dr$ becomes
$$
\frac{(1+h^4/R^4)^{-3/4}\,dh}{\sqrt{C+(A-\eta)u h^4}} .
$$
Drop the numerator factor, extend to $0<h<\infty$, and scale $h=\delta^{-1/4}x$, $u=\delta y$. Sending $\eta$ to zero proves that even turns optimized as a function of the gap cannot raise the leading coefficient.

**Below $B=0$.** The unique minimum of $k$ occurs at $r_c=\sqrt{mb/(m+b)}>\sqrt b$. Then
$$
\lim_{\delta\downarrow0}\frac{F(\delta)}{\sqrt\delta}
=2\int_{r_c}^\infty\frac{dr}{\sqrt{K(r)}} .
$$
On the increasing portion of $k$ the uniform bound gives this upper coefficient. On the decreasing portion the rescaled contribution vanishes uniformly. To see this take any sequence of arcs with gaps tending to zero. Discard arcs missing the decreasing portion and pass to a subsequence whose right endpoints there, $T_n\le r_c$, converge to $T$. At fixed $r<T$ the distance of the upper action below rest is at least $k(r)-k(T_n)$ whenever the arc contains $r$. This is bounded away from zero eventually, so the local integral is $O_r(\delta)$ there. Fixed $r>T$ is eventually outside that portion. The integrable bound $2/\sqrt K$ gives convergence to zero after division by $\sqrt\delta$, including when $T$ is a limiting endpoint. Applying this to a sequence approaching the supremum proves the claim.

For the match take $j_2=k-\delta^2$, $j_1=k-\delta^2-\delta$ on any compact interval inside $(r_c,\infty)$. Both satisfy the pressure cap and have nonzero velocity. Taylor expansion gives $D_r(k-u)=K(r)u+O(u^2)$ uniformly there, hence the scaled local integral tends to $2/\sqrt K$. Exhaust the interval. This optimized family need not obey a separate sound-speed constraint near $r_c$. The earlier compact example at large radius already achieves the exponent with subluminal sound speed.

## 4. An infinite classical winding with a finite quantum readout

For $m=-1,\ b=1/2$ choose the free ring at $j_*=1/\sqrt2$, $p=\rho$. The unsquared equations give $l,w>0$ for $r\ge1$ and
$$
D_r(j_*)=(r^2-1)^2/8.
$$
There is an exactly static solution at $r=1$ with $l=2j_*$, $w=j_*$ and $lw=1$. There is also a distinct branch on $r>1$ with both $\int dr/|v|$ and $\int |ds|/r$ diverging at the lower end. The two material rotor angles obey $dq_i/ds=p_i/(I_i r)$, so unequal classical rates give unbounded relative winding, with arbitrary phase offset. At the static point the lapse remains arbitrary. Dividing the two field equations gives $dq_1/dq_2=(p_1 I_2)/(p_2 I_1)$ when $p_2\ne0$. This is a relation of angles on a local chart. Neither a globally measured elapsed length nor a cumulative winding register is provided by it. A fixed action eigenspace alone has no relative radial phase evolution.

**Finite gap at the double root.** Take $R>1$ fixed and $j=j_*-t$, with $t$ positive and small. We can even compute the leading logarithm and its constant. The exact factorization is
$$
D_r(j)=\frac{(r^2-1)^2+(1/2-j^2)(9r^4/j^2-2)}8 .
$$
Use $z=(r^2-1)/(2r)$, $Z=z(R)$. Then
$$
H(j)=\int_1^R\frac{dr}{\sqrt{D_r(j)}}
=\sqrt2\int_0^Z \frac{dz}{\sqrt{1+z^2}\sqrt{z^2+2tC(z,j)}},
\quad C=\frac{(j_*+j)(9r^2/j^2-2/r^2)}8 .
$$
Write $C=C_*+C_1z+O(z^2+t)$ with $C_*=C(0,j_*)=2\sqrt2$ and $C_1=5\sqrt2$. Taylor expansion in $C$ around $C_*$ gives the correction
$$
-\sqrt2\,t C_1 \int_0^Z \frac{z\,dz}{(z^2+2t C_*)^{3/2}}
=-\frac{C_1}{\sqrt{C_*}}\sqrt t+O(t).
$$
The factor $(1+z^2)^{-1/2}$ in this correction has been replaced by one. The error integrands from this replacement, the linear approximation to $C$ and the Taylor remainder are collectively bounded by a constant times $t/(z^2+t)^{1/2}+t^2/(z^2+t)^{3/2}$ using smoothness and strict positivity on the compact domain. Thus the integrated error is $O(t\log(1/t))$.

For the leading term take $C=C_*$. The integral with the factor $(1+z^2)^{-1/2}$ replaced by one gives $\sqrt2\,\operatorname{arsinh}(Z/\sqrt{2tC_*})$. The correction is
$$
\sqrt2\int_0^Z \frac{(1+z^2)^{-1/2}-1}{z}\,dz+O(t\log(1/t))
=\sqrt2\log\frac{2}{1+\sqrt{1+Z^2}}+O(t\log(1/t)),
$$
by splitting the error at $\sqrt t$. Therefore
$$
H(j_*-t)=\frac{1}{\sqrt2}\log\!\left[\frac{2\sqrt2}{t}
\left(\frac{R-1}{R+1}\right)^2\right]-\frac{C_1}{\sqrt{C_*}}\sqrt t+O(t\log(1/t)).
$$
Integrate in $t$ from zero to the gap $\delta$ and divide by $\epsilon$. The magnitude of the real lift of the relative phase is
$$
\Phi_\delta=\frac{\delta}{\sqrt2\,\epsilon}
\left(\log\!\left[\frac{2\sqrt2}{\delta}\left(\frac{R-1}{R+1}\right)^2\right]
+1-\frac{2\sqrt2 C_1}{3\sqrt{C_*}}\sqrt\delta+O(\delta\log(1/\delta))\right).
$$
This remains finite for a fixed sufficiently small positive gap. The divergence in the classical tangent response is integrable in action. This describes the limit of cuts $r\downarrow1$ on the monotone branch. It says nothing about matching solutions through the static point.

**Quantized example with fixed inertias.** Set $\kappa=1$, $I_1=I_2=I=5/\sqrt2$ and $\hbar=1/n$, $n\ge2$ integer. The rotor momentum labels $(2n,n)$ and $(2n-1,n+1)$ have the same total momentum. The corresponding actions are $j_*$ and $j_*-\delta$, with $\delta=(n-1)/(I n^2)$. Thus
$$
\Phi_\delta=\frac15\left(\log n+\log\!\left[10\left(\frac{R-1}{R+1}\right)^2\right]+1\right)
-\frac23\sqrt{\frac{2}{5n}}+O(\log(n)/n) .
$$
A single relative angle readout detects phase only modulo $2\pi$. The growing lift as $n$ increases counts possible variation across the family of radius cuts and different values of $\hbar$. It gives no mechanism to accumulate permanent outcomes. No rotor starts in a specified state for any of the bounds.

## Verification

[Turns.lean](Turns.lean) verifies the acceleration and curvature identities, pointwise inequalities, derivative, uniqueness and bounded-length steps. [Counter.lean](Counter.lean) verifies the polynomial and sound-speed certificates, harmonic orbit identities, double-root factorization, static data and mode gap. [Gap.lean](Gap.lean) checks the algebraic bounds behind the three exponents. Each file prints the axioms of its theorems. [check.py](check.py) independently tests the rational inequalities and interpolates the return certificates using exact fractions. A separate floating-point quadrature compares the original log momentum difference to the three-term rotor prediction at several radii and spacings. This numerical check is not an interval proof.

The shell reduction, construction of the constitutive laws, integration and asymptotics are written arguments. The Lean files verify individual steps and do not formalize gravity, the radial quantization or the full asymptotic theorems.
