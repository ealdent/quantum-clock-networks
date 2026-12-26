# All finite comparison factors collapse to one

[Study 26](README.md) · [One comparison](Square.md) · [Absolute error](Undamping.md) · [Cost of a rare outcome](Rare.md)

Use the two opposite inclusions and notation of [the square test](Square.md). Put $A=e^{-P}$, $B=e^{-Q}$, $T=AB$, $F=U(1)V(1)$, $G=V(1)U(1)$ and $X=G^* F$.

**Theorem.** At a single pair of positive steps, if there is *any* uniform finite $c$ with
$$
\|BAh\|\le c\,\|ABh\|\qquad\text{for all }h,
\tag{1}
$$
then the two translation groups commute at all arguments. Otherwise both ratios of success probabilities are unbounded on unit vectors, at **every** pair of positive steps. The denominators are always positive.

The theorem uses the common modular structure. In finite dimension two invertible positive matrices always admit a finite ratio. They can easily fail to commute. The arbitrary steps in the theorem follow by rescaling each positive generator separately. The reverse comparison uses the same proof with the roles exchanged.

## Pulling a comparison back to the real space

Let $R=\Delta_M^{1/4}$, $J=J_M$ the modular conjugation and $K=\overline{M_{\rm sa}\Omega}$. The operator $R$ is positive, injective, densely defined with dense range. Since $JRJ=R^{-1}$, the Tomita fixed space satisfies
$$
K=\{x\in\operatorname{Dom} R:JRx=Rx\}.
$$
Indeed $JR^2 x=x$ implies $Rx=RJ R^2 x=J R x$. Conversely $JRx=Rx$ implies $Rx\in\operatorname{Dom}R$ and $R^2x=Jx$.

The translations satisfy $JU(a)J=U(-a)$ and likewise for $V$. This follows either from the modular translation theorem or by evaluating the strip formula for a translation preserving $K$ at its top edge. Hence $A,B$ commute with $J$. The midpoint formulas for $a,b\ge0$, **on the domain of $R$**, are
$$
R U(a)x=e^{-aP}R x,\qquad R V(b)x=e^{-bQ}R x .
$$
To check domains, write $D_s=\Delta_M^{-is/(2\pi)}$. On the real axis $D_s U(a)x=U(ae^s)D_s x$. Test the left side against vectors with compact $\log\Delta_M$ spectrum, moving $D_s$ across the inner product. The right side has a bounded analytic continuation up to $\mathrm{Im}\,s=\pi/2$ for $x$ in the given domain. Boundary uniqueness gives the formula on this test core at the midpoint, hence in the domain by self-adjointness. The corresponding formula for $V$ uses $be^{-s}$. Taking adjoints of these operator inclusions gives
$$
R e^{-aP}x=U(-a)Rx,\qquad R e^{-bQ}x=V(-b)Rx.
\tag{2}
$$

**Core lemma.** $T(\operatorname{Dom}R)$ is a core for $R$. Density of $T\mathcal H$ in the Hilbert norm alone would not suffice.

For the first factor, on the graph of $R$ the map is $(h,k)\mapsto(e^{-aP}h,U(-a)k)$. If a continuous linear functional on the graph vanishes on the image at $a=1$, it vanishes for every $a\ge1$ by (2). Extend the functional to the ambient direct sum. Its value on a fixed graph vector under this map is analytic for $\mathrm{Re}\,a>0,\ \mathrm{Im}\,a<0$ with continuous boundary values by positivity. Vanishing on a boundary ray forces vanishing at zero. One can use $a=e^z$ and strip uniqueness, with conjugation to switch sides. Thus the first image is graph dense. For $B$ use the upper right quadrant. Each map acts boundedly on the graph, so the conclusion holds for their composition as well.

Now take any $x\in\operatorname{Dom}R$, $y=Rx$. By (1) the functional $Th\mapsto\langle y,T^*h\rangle$ is bounded on the range, with inner products linear in the second argument. Thus there exists $z$ with
$$
\langle z,Th\rangle=\langle y,T^*h\rangle\qquad(h\in\mathcal H),\qquad T^* z=T y.
$$
For $h\in\operatorname{Dom}R$, (2) gives $RTh=G^*Rh$ and $RT^*h=F^*Rh$. Consequently
$$
\langle z,Th\rangle=\langle x,F^*Rh\rangle
=\langle Xx,G^*Rh\rangle=\langle Xx,RTh\rangle.
$$
The core lemma and self-adjointness imply $Xx\in\operatorname{Dom}R$ and $RXx=z$. When $x\in K$, $Jy=y$, so $T^*Jz=Ty=T^* z$. Injectivity yields $Jz=z$. We have proved $XK\subseteq K$, exactly $FK\subseteq GK$. The [one-inclusion theorem](Square.md) finishes the proof.

## A second way to remove the factor

Here the analytic strip theorem for a general endomorphism is unnecessary. We use only the translation identities already established, the Tomita fixed space and spectral integration.

On $\operatorname{Dom}R^2=K+iK$, write $v=a+ib$. Then $JR^2v=a-ib$. Since $X$ is a complex unitary preserving $K$ in the forward direction,
$$
Xv\in\operatorname{Dom}R^2,\qquad \|R^2Xv\|=\|R^2v\|.
$$
For $t>0$ let
$$
m_t(x)=\min_{v\in\operatorname{Dom}R^2}\bigl(\|x-v\|^2/t^2+\|R^2v\|^2\bigr).
$$
Use $Xv$ as competitor to get $m_t(Xx)\le m_t(x)$. The minimizer is $v=(I+t^2R^4)^{-1}x$, by expanding the two squares. In the spectral measure $\mu_x$ of $R$,
$$
m_t(x)=\int \frac{r^4}{1+t^2r^4}\,d\mu_x(r),\qquad
\int_0^\infty m_t(x)\,dt=\frac{\pi}{2}\|Rx\|^2 .
$$
Only the second moment is required. Truncating at $n$ gives the integrable multiplier $r^2\arctan(nr^2)$. It follows that $\|z\|=\|RXx\|\le\|Rx\|=\|y\|$. The earlier functional identity now gives $|\langle y,T^*h\rangle|\le\|y\|\|Th\|$ on the dense range of $R$. Hence $\|BAh\|\le\|ABh\|$ and the norm argument of [Square §4](Square.md) applies.

## Verification and experimental meaning

* [ImageFactor](formal/ImageFactor.lean), [GraphCore](formal/GraphCore.lean), [Quarter](formal/Quarter.lean) and [RatioTest](formal/RatioTest.lean) check the factorization, graph-core argument, transport, inclusion and normalized witnesses for unbounded ratios if inclusion fails.
* [RealForm](formal/RealForm.lean), [GraphMetric](formal/GraphMetric.lean), [TomitaNorm](formal/TomitaNorm.lean), [MetricWeight](formal/MetricWeight.lean), [SpectralCost](formal/SpectralCost.lean) and [RemoveFactor](formal/RemoveFactor.lean) check the second route including the integral, graph minimization and removal of the finite factor.
* The graph, conjugation, analytic matrix entries, spectral measures and resolvent identities are inputs. Their identification with the physical operators uses the standard modular and spectral theorems in writing. The factorization is the elementary range argument behind [Douglas' theorem](https://doi.org/10.1090/S0002-9939-1966-0203464-3).

This theorem has a delicate operational limitation. A small **absolute** discrepancy can coexist with arbitrarily large relative errors. And even with a finite mean-energy budget, the [largest possible relative error](Rare.md) can grow extraordinarily fast as the budget increases. Neither a few typical preparations nor finitely many successful trials certify (1).
