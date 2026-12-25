# A continuum test of the interior dilaton detector

**The previous two-sample proposal faces a field-theory obstruction.** In the standard vacuum representation of a chiral current on a larger ray, every linear interior dilaton sample that senses the homogeneous gain has a logarithmically divergent scalar stress variance when localized to the diamond. There is a stronger obstruction for a bounded operation. The associated finite dilation of the current on only one side of the tip cannot be implemented there by a local unitary. This result is conditional on how the region sits in a larger theory.

There is also a positive result. Smooth samples that exactly cancel the problematic terms still detect certain **material** disturbances by the gravitational constraint alone. They lose all sensitivity to the homogeneous gain. The measurement of the geometric clock and the measurement of matter must be kept separate.

## 1. Where the issue enters

Use the affine fractional variable $q\in(0,1)$ and the [previous gravitational reduction](../../jt-observer/geometry/README.md). In its normalization the field obeys $\Phi''=-T$. Fix both corner dilatons $C_L,C_R$, write $G=C_L+C_R-2\Phi_0$ and use the same zero-tip-regulator limit. On the right ray,
$$
\Phi(q)=(1-q)\Phi_0+q C_R +\int_0^1 (\min(q,x)-qx)\,T(x)\,dx .
$$
This is a distributional prescription to be tested, not an assumption that every term gives a quantum observable. For a real test density $w\in C^\infty_c(0,1)$, consider $F_w=\int w\Phi$. Write
$$
M=\int w,\qquad N=\int q w(q)\,dq,\qquad
W(x)=\int w(q)(\min(q,x)-qx)\,dq .
$$
Then $F_w=(M-N)\Phi_0+N C_R+T(W)$. Inside the interval $W''=-w$. Near the tip and corner respectively
$$
W(x)=Ax,\qquad W(x)=B(x-1),\qquad
A=M-N,\quad B=-N .
$$
Increasing the gain by $k$ at fixed corners and fixed fractional matter changes $F_w$ by $rk$ with $r=-A/2$. The same number that controls gain sensitivity fixes the first derivative of the required stress weight at the tip.

The [source construction, equations (2.5), (2.7), (2.10)–(2.13)](https://arxiv.org/pdf/2611.34924#page=8) gives the null equation, canonical data and a Gaussian representation. We add a **specific representation test**. Take the current on this interval to be the restriction of the ordinary positive-frequency current on the real line, with no new edge degrees of freedom. An operator localized inside is to act trivially on current observables outside. Take the gravitational gain as a separate commuting factor in fractional coordinates. This is stronger than merely specifying a Gaussian representation on the finite interval. In particular, a pure state on an isolated segment should not automatically be equated to the restriction of the full-line vacuum, which has correlations across the cuts.

The vacuum here specifies the representation for the ultraviolet test. It is not the preparation of an observer. There is no detector reset, external pulse, clock run, or ordered pair of readings.

## 2. An exact coefficient and a robust regulator bound

Use $\widehat f(p)=\int e^{ipx}f(x)\,dx$ and the chiral vacuum convention
$$
\langle J(f)J(h)\rangle=C\int_0^\infty p\,\overline{\widehat f(p)}\widehat h(p)\,dp,\qquad C=\hbar/(4\pi),
$$
for real test functions. This gives $[J(f),J(h)]=(i\hbar/2)\int f h'$. The stress is $T={:}J^2{:}$ with vacuum subtraction. Other c-number subtractions change its mean but leave the variance unchanged. For smooth real $H$ the two possible cross-contractions in the vacuum give
$$
\begin{aligned}
\operatorname{Var}_\Omega T(H)
&=2C^2\int_{p,t>0}pt|\widehat H(p+t)|^2\,dp\,dt\\
&=\frac{C^2}{3}\int_0^\infty k^3|\widehat H(k)|^2\,dk.
\end{aligned}
$$
The factor follows from $\int_0^k p(k-p)dp=k^3/6$. This normalization uses the stated current. See [Fewster and Hollands on smeared conformal stress](https://arxiv.org/abs/1805.04281) for background.

**Sharp high-frequency asymptotic.** Extend $W$ by zero outside the interval. Its distributional second derivative is $-w+A\delta_0-B\delta_1$. In the variance formula with frequency cutoff $\Lambda$ the result is
$$
\boxed{
V_\Lambda=\frac{C^2}{3}(A^2+B^2)\log\Lambda+O(1),\qquad
A^2+B^2=4r^2+B^2 .
}
$$
Indeed the high-frequency integrand apart from $C^2/3$ is $|A-Be^{ik}-\widehat w(k)|^2/k$. The cosine cross term has bounded integral from 1 by integration by parts, and $\widehat w$ decays rapidly. The lower part is finite because the original weight is compact and integrable. This is a diagnostic cutoff in dimensionless fractional coordinates. It is not a new physical boundary condition.

The two normalized interior averages centered at $1/4$ and $3/4$ with weights $-4,+4$ give $M=0,N=2$, hence coefficient **8** in units of $C^2/3$. Literal point samples have additional jumps of the first derivative in the interior. Their four jumps are $-2,+4,-4,+2$, so the corresponding coefficient is **40**. Smoothing the two samples removes only the extra 32. For any zero-total-weight differentiator with this gain response the coefficient remains 8. Without that requirement a signed combination can achieve 4 at $r=1$ by setting $N=0$. If the two rays are independent vacuum currents and the total response is $r$, the sum of their coefficients is at least $2r^2$ by Cauchy–Schwarz. This last inequality need not apply with glued, correlated edge sectors.

**An arbitrary smooth collar does not cure the limit.** For $H$ smooth, compactly supported inside $(0,1)$, the same variance equals
$$
\frac{C^2}{6}\iint_{\mathbb R^2}
\frac{|H'(x)-H'(y)|^2}{(x-y)^2}\,dx\,dy .
$$
This follows by Plancherel in one coordinate and $\int_{\mathbb R}(1-\cos(ku))/u^2\,du=\pi|k|$. Retain just pairs with one coordinate inside and one outside, in both orders. This gives
$$
\operatorname{Var}_\Omega T(H)\ \ge\
\frac{C^2}{3}\int_0^1 |H'(x)|^2\left(\frac1x+\frac1{1-x}\right)dx .
$$
If $|H'|\ge b$ on $[\epsilon,\ell]$ at the tip, its contribution is at least $(C^2/3)b^2\log(\ell/\epsilon)$ regardless of the design of the transition inside the discarded collar. There is a separate bound at the corner. Even pointwise recovery of the target slopes away from the cut forces divergence by Fatou's lemma. A gain factor with finite variance cannot cancel this divergence if the scalar marginal is the vacuum. The result excludes a finite-vacuum-variance detector of this linear form. Infinite variance alone would **not** exclude a bounded measurement of a function of it.

## 3. Stronger test using only bounded field operators

For the current in §2, the smooth stress charge generates reparametrization of the current. Formally $[T(H),J(f)]=i\hbar J(H f')$ by the central current commutator. On compact subintervals the usual Weyl action pulls the test function along this diffeomorphism. A proposal to use $F_w$ as the generator of a finite displacement, with the indicated stress action on interior currents, therefore has a very specific boundary test. Near zero $W(x)=Ax$ exactly, so the reparametrization is multiplication by some $a>0$, $a\ne1$ for a nonzero displacement and $A\ne0$. Locality requires the map to be the identity on the other side. The sign convention may replace $a$ by $a^{-1}$. Both cases are covered. The displacement parameter labels algebra elements, with no temporal interpretation.

**Claim.** No local unitary in the ambient vacuum representation has this action on every interior smooth current Weyl operator. This remains true with an arbitrary other tensor factor. The same argument excludes normal channels that realize the specified action on joint products with the exterior. It also applies if such a channel sends the interior and exterior Weyl unitaries separately to the stated unitaries, since exact preservation as unitaries puts them in the multiplicative domain. An exterior probe is used as a mathematical locality check. The observer need not control it.

**Proof.** Let $\mathcal W(f)=e^{iJ(f)}$. For fixed real $f$ put $f_\epsilon(x)=f(x/\epsilon)$. Its one-particle amplitude is proportional to $\sqrt p\,\epsilon\,\widehat f(\epsilon p)$. It has constant norm and tends weakly to zero as $\epsilon\downarrow0$, first on bounded frequency supports and then by density. Matrix elements between coherent vectors consequently give
$$
\mathcal W(f_\epsilon)\ \longrightarrow\
e^{-\langle J(f)^2\rangle/2} I
$$
weakly. The factor follows by normal ordering. Coherent vectors are total, and the operators are uniformly bounded. Hence every normal state, including any reduction of a normal state with an arbitrarily correlated memory, has this same limit.

Take two nonnegative smooth bumps $l(x),r(y)$ supported near $x=y=1$ on the positive line. Place the first on the negative side by reflection. Their Weyl operators commute by disjoint support. Shrink the pair by $\epsilon$. The proposed action leaves the left bump unchanged and gives the right bump scale $a\epsilon$ instead. Single-bump variances are dilation invariant. The cross covariance changes from
$$
-C\int l(x)r(y)\frac{1}{(x+y)^2}\,dx\,dy
\quad\text{to}\quad
-C\int l(x)r(y)\frac{a}{(x+a y)^2}\,dx\,dy .
$$
These expressions follow from the kernel $-C/(x-y)^2$ at distinct points. The kernels differ strictly on sufficiently small supports because
$$
\frac14-\frac{a}{(1+a)^2}=\frac{(1-a)^2}{4(1+a)^2}>0 .
$$
Thus the weak limit of the product changes. Any fixed unitary conjugation preserves the original scalar weak limit, a contradiction. Any normal unital channel would preserve it as well. For fixed $a$ and bumps the absolute difference of the two limiting scalar expectations lower bounds the supremum error over all shrinking probe pairs of any proposed local implementation. There is no claim of a finite gap if the smallest probe size is fixed.

This direct calculation is consistent with [Del Vecchio, Iovieno and Tanimoto, Theorem 3.6 and §5](https://arxiv.org/pdf/1811.04501#page=16) on nonsmooth maps, solitons and the vacuum current representation. The present argument needs only the one-sided behavior and does not assume that a theorem about one singular point covers both endpoints of our weight.

**Scope.** The claim tests a local implementation of the proposed finite stress displacement. A gate with a different action on the fields need not satisfy it. The obstruction can fail if the apparatus has access across the cut, if the transformation acts on both sides with the same limiting slope, or if the physical representation changes. For example, extending the vector field smoothly across both endpoints gives the same flow strictly inside and a regular generator on the larger line, but it necessarily acts outside. An approach with a nonlocal gravitational dressing, a different boundary algebra or edge fluctuations must account for that difference explicitly. Neither this result nor the variance estimate rules out every gravitational observable.


## 4. A different representation reverses the answer about implementability

There is a concrete reason to keep the ambient-vacuum hypothesis visible. Consider just the current generated by compact interior test functions. Treat the *open interval* as a complete line in the coordinate
$$
z=\log[q/(1-q)],\qquad q(z)=e^z/(1+e^z).
$$
This is a position coordinate. The scalar symplectic form $\int f\,h'$ is unchanged by the reparametrization. Use the ordinary pure current vacuum on the $z$ line and define stress by subtracting its covariance. This defines a representation on the open ray independently of any exterior. It does not quantize the common scalar zero mode or specify matching at the tip.

In this representation $T_q(W)$ has pulled-back weight
$$
H(z)=\frac{W(q(z))}{q(z)(1-q(z))}.
$$
Near $-\infty$ this is exactly $A(1+e^z)$, and near $+\infty$ exactly $-B(1+e^{-z})$. Consequently $H'$ and all its derivatives decay rapidly. In the variance norm the right expression for the noncompact weight is
$$
\frac{C^2}{3}\int_0^\infty p\,|\widehat {H'}(p)|^2 dp <\infty .
$$
For example multiply $H$ by a fixed smooth cutoff equal to one on $[-1,1]$ evaluated at $z/R$. The derivatives of these approximants converge to $H'$ in square norm with their first derivatives: the extra cutoff derivatives have size $O(1/R)$ on length $O(R)$ and the tails of $H'$ decay exponentially. Plancherel then gives convergence in the displayed norm. This gives a finite vacuum fluctuation vector for that subtraction prescription.

**The finite map is implementable on this current space.** Here is a direct check of the [Shale condition for bosonic Fock space](https://arxiv.org/pdf/1811.04501#page=21). A finite flow map $h$ of $H$ or its inverse is an increasing bi-Lipschitz diffeomorphism, equal to $z$ plus constants up to exponentially small corrections on the two tails, with $h'-1$ and its derivatives rapidly decaying. This follows by integrating a bounded smooth field whose derivatives have those tails for a finite group parameter. Its pullback acts boundedly on the one-particle space by the half-derivative double-integral norm and change of variables. To implement the symplectic map on Fock space one must show that its mixed-frequency block is Hilbert–Schmidt, meaning that the squared kernel is integrable.

With frequencies $p,t>0$ of opposite signs in the two slots, the kernel up to constants is
$$
\sqrt{p/t}\int e^{i(pz+t h(z))}\,dz .
$$
This is obtained by pulling back one Fourier mode and normalizing by the square roots of frequency. Put $R=p+t$, $\xi=t/R$, and $D=1-\xi+\xi h'$ which is uniformly positive. Integrate by parts at positive $R$, interpreting the oscillatory integral with an Abel regulator at infinity. The constant-slope tails give no endpoint contribution there. The absolute value becomes
$$
\frac{\sqrt{pt}}{R^2}
\left|\int e^{i(pz+t h(z))}\frac{h''(z)}{D(z)^2}\,dz\right| .
$$
For $R\le1$ the integral is $O(R)$ uniformly in $\xi$. The same integral without the phase vanishes, since $h'$ tends to one at both ends, and subtracting the phase at zero leaves a bound by a constant times $R|z|$. For $R\ge1$ another integration by parts gives $O(1/R)$ uniformly, using integrable derivatives and the lower bound on $D$. Squaring and using $dp\,dt=R\,dR\,d\xi$ gives a finite bound proportional to
$$
\int_0^1 \xi(1-\xi)d\xi\int_0^\infty \min(R^2,R^{-2})\,\frac{dR}{R}.
$$
Thus each finite map admits a unitary implementation on this open current space. This proof tests implementability of the reparametrization, not which self-adjoint generator or boundary coupling a gravity action realizes. No apparatus or clock sequence follows from the existence of an implementing unitary.

**Price of the change.** With the *ambient* subtraction instead, the current covariance on the open interval differs from the ambient one by a position-dependent finite part. Expanding $z'(q)z'(p)/(z(q)-z(p))^2$ about $p=q$ gives the leading pole $1/(q-p)^2$ and the constant $\{z,q\}/6$ with $\{z,q\}=z'''/z'-3(z''/z')^2/2$. For this coordinate $\{z,q\}=1/[2q^2(1-q)^2]$. Thus the mean stress relative to the ambient subtraction is $-C/[12q^2(1-q)^2]$. Weighting it with a nonzero endpoint slope gives a nonintegrable logarithmic term at that end. Accidental cancellation between endpoints with a common cutoff does not supply absolute integrability. This representation is not a regular vacuum through the cut. It changes a physical input. The original Gaussian widths and the treatment of matching would have to justify such a choice.

## 5. What can survive entirely inside the interval?

For the ambient test of §2, a smooth interior density avoids both derivative jumps **exactly when**
$$
M=N=0 .
$$
Then $W$ vanishes in collars of both ends and is smooth, with $W''=-w$. Conversely any smooth compact $H$ inside the interval gives $w=-H''$ and $W=H$ by the Dirichlet problem. This gives a complete class of regular linear dilaton samples with the stated support and representation. They are blind to $G$ because their response to every affine homogeneous solution vanishes.

A material signature remains. Choose $H\ge0$ smooth and compact, and a real compact current test $f$ with $H(f')^2$ nonzero. The operator identity in this reduced description is
$$
A=-\int H''\Phi = T(H).
$$
Compare any admitted joint state to the equally weighted conjugations by $e^{\pm i\kappa J(f)}$. These conjugations also describe the unread instrument with scalar operators $\cos(\kappa J(f))$ and $\sin(\kappa J(f))$. The current commutator shifts $J(x)$ by opposite c-numbers $\pm\kappa\hbar f'(x)/2$ in the two terms, up to exchanging the signs. Normal-ordered squaring and averaging cancels the linear part. For states with the required finite means the difference in $A$ is exactly
$$
\delta=\frac{\kappa^2\hbar^2}{4}\int H(f')^2 .
$$
No initialization or independence of a memory enters. Disjoint support gives a null control and all functions of the local compensated stress then commute with these kicks. The positive expression describes an imprint in geometry of a specified disturbance to the scalar field. It does not convert that imprint into a changed marginal of an untouched memory, demonstrate physical collapse, or give an onset. See the [imprint analysis](../imprint/README.md) for readout bounds and further alternatives.

## 6. Checks

[Edge.lean](Edge.lean) verifies the two Green kernel tails, moment cancellation and one- and two-ray variance coefficients, the logarithmic collar integral inequality, the strict cross-kernel difference in an open neighborhood, the uniqueness-of-limit step, the opposite-shift square identity, the Schwarzian reduction, and both radial integral bounds in the open-interval construction. [check.py](check.py) tests the finite reductions with exact rationals on moment triples, scaled kernels, discrete Green inversions and stress shifts. The continuum Fourier, representation, weak-limit, Shale and gravitational arguments are written proofs. No claim is made that the geometric action by itself supplies a particular implementation.
