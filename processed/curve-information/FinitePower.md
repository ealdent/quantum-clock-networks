# How close is binary signaling at a measurable peak power?

For **one real coherent amplitude**, with peak mean photon number $t=0.05$ at the receiver, the best two signals carry between $0.2760322234973004$ and $0.2760322234973006$ bits of Holevo information. The full continuum improves this by only

$$
\boxed{3.53900\,10^{-50} < (C-C_2)/\log 2 < 3.53902\,10^{-50}\quad\text{bits per use}.}
$$

This is a finite-power bound under the ideal model in [Optics.md](Optics.md). It does not substitute an asymptotic formula at this power. It compares optimal information rates under collective decoding with a shared phase reference. The gain has no plausible operational importance at this scale. The point is to resolve the mathematics of optimal alphabets where ordinary floating-point subtraction gives zero.

## A bound for every $0<t\le1/20$

Use the notation of [Optics.md](Optics.md), in nats. Write $r_0=1-\mathrm{sech}\,t$, $B=\log(a/b)$, $\kappa=h_e+bB/r_0$, $\delta=e^{-\kappa}$, $u=x^2$, $d=t-u$. Then

$$
C-C_2\ \le\ \delta+\frac{z}{1-z},\qquad z=\exp(-B/(2t^2)).
$$

**Proof.** In the orthogonal complement of the three-dimensional span of the endpoints and vacuum use the operator $N$ obtained by orthogonalizing the projections of photon vectors $|3\rangle,|4\rangle,\ldots$ in this order. Give them consecutive eigenvalues starting at one, skipping dependencies. This spans the complement since projecting the odd and even endpoint expansions expresses the projections of $|1\rangle$ and $|2\rangle$ in terms of the rest. Write $Q$ for the complementary projection. Extend the three-dimensional trial cost $K_*$ by $\kappa I+(B/(2t^2))N$ on that complement. Its partition function is $1+\delta/(1-z)$, which suffices once every letter has cost at most $C_2$ since $\delta<1$.

The full cost is
$$
C_2 - B F(u)+\frac{B}{2t^2}\langle Q\psi,NQ\psi\rangle,\qquad
F(u)= b-p_o(u)-\frac b{r_0}(1-p_e(u)-p_o(u)).
$$
Here $p_e,p_o$ are the squared overlaps with the even and odd normalized endpoint superpositions. We show
$$
F(u)\ge 0.6\,u d/t,\qquad \langle Q\psi,NQ\psi\rangle\le u d^2.
$$
These suffice since $0\le d\le t$.

Put $A(u)=\sinh^2\sqrt{tu}=\sum_{k\ge1}2^{2k-1}(tu)^k/(2k)!$. Then $p_e=e^{-u}(1+A)/\cosh t$ and $p_o=e^{-u} A/\sinh t$. On the specified interval,
$0\le A\le0.051t$, $A'\ge t$, $0\le A''\le t^2$.
Indeed the series for $A$ starts at $tu$, that for $A''$ at $2t^2/3$, and successive term ratios in both series are below $1/100$ by $tu\le1/400$ (at $u=0$ use continuity). Also $\sinh t\le1.01t$ by its series and $e^{-u}\ge0.95$. Hence
$$
p_e''\le1.01,\qquad p_o''\le -1.7.
$$
For the latter use $A''-2A'+A\le -1.899t$ before multiplying by $e^{-u}/\sinh t$. Since $b\ge t-t^2$ and $r_0\le t^2/2$ by integrating $\mathrm{sech}\,t\tanh t\le t$, we have $b/r_0\ge1.9/t$. Thus
$$
F''=(b/r_0)p_e''+(b/r_0-1)p_o''\le-1.2/t.
$$
The zero endpoint values $F(0)=F(t)=0$ give the first estimate by concavity after subtracting the proposed parabola.

For the second estimate, $\|\sqrt N Q|n\rangle\|\le\sqrt{n-2}$ for $n\ge3$. The projected odd series can replace $u^k$ by $u^k-t^k$ since the odd endpoint is killed. In the even series omit vacuum and replace $u^k$ by $u^k-ut^{k-1}$ for the same reason. In norm after applying $\sqrt N$, the odd contribution is bounded by
$$
\sqrt u\, d\sum_{k\ge1}\frac{\sqrt{2k-1}\, k t^{k-1}}{\sqrt{(2k+1)!}},
$$
and the even contribution by
$$
u d\sum_{k\ge2}\frac{\sqrt{2k-2}\,(k-1)t^{k-2}}{\sqrt{(2k)!}}.
$$
The first terms of the sums are $1/\sqrt6$ and $1/\sqrt{12}$ and successive ratios are below $1/10$ in each. Their sum is below one, and $u\le\sqrt u$. The series converge in the graph norm of $\sqrt N$ by these majorants. This proves the bound and the uniform cost comparison. ∎

## Lower estimate and numerical enclosure

For $t=1/20$ take the three amplitudes with vacuum weight $\varepsilon=\delta/r_0$ and equal remaining probabilities on the ends. Using the finite bounds verified in [Optics.lean](Optics.lean), put $s_0=2\varepsilon^2r_0$. The script checks $\varepsilon<1$ and $a+\varepsilon(b-2r_0)>1/2$. Thus

$$
C-C_2\ge\delta-
\left[\frac{b B}{r_0}s_0+
\frac{(\varepsilon b+s_0)^2}{a}
+\varepsilon^2 b+\frac{s_0^2}{\delta}\right].
$$

[check_optics.py](check_optics.py) evaluates the two estimates with outward rational rounding, using the alternating exponential series after division by 128, seven squarings, and the positive inverse-hyperbolic-tangent series for logarithms with a geometric remainder. At this $t$, $z=(b/a)^{200}$. The test vacuum weight lies between $1.96448$ and $1.96450$ times $10^{-47}$. This is a trial distribution. The argument does not require knowing the exact optimizer.

The upper estimate is analytic, the finite numerical evaluation is exact rational arithmetic and the lower spectral inequalities have partial Lean coverage. An independent verification of the full optical model and proof remains necessary.
