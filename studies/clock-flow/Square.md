# One comparison forces the full translation law

[Study 26](README.md) · [Recognizing one line](CausalLine.md) · [Spacetime](LightCone.md) · [A curved alternative](Curvature.md)

Two clocks in the same state each supply a nonnegative generator. Do their individually consistent changes fit together? It might seem necessary to compare every combination of displacements. Under opposite modular scaling, one inclusion at **one pair of positive steps** suffices. An alternative test compares probabilities after energy filtering and admits a stability estimate.

## 1. The hypotheses

On the same nontrivial factor $M$ with cyclic separating $\Omega$, run [the recognition test](CausalLine.md) with the filter and, on another pair of sets, its inverse. This supplies opposite standard half-sided modular inclusions $N_+,N_-\subset M$. Equivalently start with the two inclusions themselves. Write
$$
\begin{aligned}
P&=\overline{(\log\Delta_{N_+}-\log\Delta_M)/(2\pi)}\ge0,& U(a)&=e^{iaP},\\
Q&=\overline{(\log\Delta_{N_-}-\log\Delta_M)/(2\pi)}\ge0,& V(b)&=e^{-ibQ},\\
D_s&=\Delta_M^{-is/(2\pi)}. &&
\end{aligned}
$$
Both $U(a)$ and $V(b)$ take $M$ into itself by conjugation for nonnegative arguments and fix $\Omega$. Conjugating the second inclusion to the conjugate Hilbert space reduces its sign convention to the first. The two covariances are
$$
D_s U(a)D_s^*=U(e^s a),\qquad D_s V(b)D_s^*=V(e^{-s} b).
$$
This is where the opposite signs matter. We **do not** assume that the two groups commute.

Write $W\cdot M=WM W^*$, $K=\overline{M_{\rm sa}\Omega}$ a closed real subspace, $F=U(1)V(1)$ and $G=V(1)U(1)$. Put $A=e^{-P}$ and $B=e^{-Q}$. These are positive contractions with dense ranges. The same statements hold at any prescribed positive pair of steps by scaling $P,Q$ separately.

## 2. Equivalent tests

Each of the following implies all the others.

1. $U(a)V(b)=V(b)U(a)$ for every real $a,b$.
2. $F\cdot M=G\cdot M$.
3. The two final algebras are comparable by inclusion in **either** direction.
4. The two real subspaces $F K$ and $G K$ are comparable by inclusion in either direction.
5. For all unit vectors $\xi$, $\|BA\xi\|^2\le\|AB\xi\|^2$, or the reverse inequality for all unit vectors.
6. One of those two comparisons holds with **any fixed finite multiplicative factor** on the right. See the [graph-core proof](Ratio.md).

The last test compares success probabilities of two ordered pairs of contractions, if one can implement them. Real-subspace inclusion can also be expressed using vanishing **mean** commutators against the entire complementary real space. In a standard representation $K'=\overline{M'_{\rm sa}\Omega}$ is the symplectic complement for $\mathrm{Im}\langle\cdot,\cdot\rangle$. Thus $FK\subset GK$ says $\mathrm{Im}\langle GY\Omega,FX\Omega\rangle=0$ for all self-adjoint $Y\in M',X\in M$. Access to the complement is a substantial resource. The comparisons involve whole spaces or all inputs. “One” refers to the pair of displacements.

## 3. From inclusion to a probability inequality

The first three forward implications are immediate since all the unitaries fix $\Omega$. Suppose $F K\subset G K$. Then $X=G^*F$ maps $K$ into itself. By the standard-subspace strip criterion in [Longo and Witten, Lemma 2.1](https://arxiv.org/pdf/1004.0616#page=4),
$$
X_s=D_s X D_s^*
$$
extends boundedly and weakly continuously to $0\le\mathrm{Im}\,s\le\pi$, analytically in the interior, with top edge $J_M X_s J_M$ above real $s$. The norm is at most one by the three-lines bound on the matrix entries. This use of modular theory is crucial. An arbitrary unitary mismatch has no such bound.

For real $s$ the definition of $X$ gives
$$
U(e^s)V(e^{-s})=V(e^{-s})U(e^s) X_s .
$$
On the strip both $e^{i e^s P}$ and $e^{-i e^{-s} Q}$ are contractions, analytic in the interior by positive energy and strongly continuous to the edges by spectral integration. Products with the weakly continuous $X_s$ have continuous matrix entries there, since the other factors and their adjoints converge strongly. Boundary uniqueness from [Strip](formal/Strip.lean) continues the identity. At $s=i\pi/2$,
$$
AB=BA\,C,\qquad C=X_{i\pi/2},\qquad\|C\|\le1.
$$
Taking adjoints gives $BA=C^*AB$, hence the first inequality in test 5. If $GK\subset FK$, use the reversed product identity with $F^*G$. The same analytic functions give the reversed inequality.

## 4. A quantitative argument without inverting a heat kernel

Here is a useful independent statement for **arbitrary** positive contractions $A,B$, also with zero modes. Assume
$$
\|BAx\|^2\le\|ABx\|^2+\delta\|x\|^2\qquad(x\in\mathcal H),\qquad \delta\ge0.
$$
Then for every $t>0$,
$$
\boxed{\displaystyle
\|AB-BA\|\le\frac{2\log(1+t)}{t}+\frac{\delta t}{2}.
} \tag{1}
$$
In particular zero slack forces equality. For small $\delta>0$, taking $t=\sqrt{\log(1/\delta)/\delta}$ gives an upper bound of order $\sqrt{\delta\log(1/\delta)}$. We have no matching lower rate here. This is a statement about an error uniform over states, not a conversion of a finite sample into such a bound.

Put $L=iAB$, $x(s)=e^{sL}x$ and $h(s)=\|x(s)\|^2$ for $x\ne0$ and real $s$. This auxiliary orbit is a tool in a proof. Its squared $B$-length is fixed, since $\mathrm{Re}\langle Bx,iABx\rangle=0$. Thus
$$
\|x'(s)\|^2\le\|Bx(s)\|^2\le\langle x(s),Bx(s)\rangle\le\|x\|^2,\qquad
h(s)\le(1+|s|)^2 h(0).
$$
As $L^*=-iBA$, at $y=x(s)$,
$$
h'=\langle y,(L+L^*)y\rangle,\qquad
h''=\|(L+L^*)y\|^2+\|Ly\|^2-\|L^*y\|^2.
$$
The assumed inequality and Cauchy–Schwarz give $h h''-(h')^2\ge-\delta h^2$. The function $\log h(s)+\delta s^2/2$ is convex. Bound its tangent at zero using its values at $t,-t$. This proves (1) on quadratic forms and then in norm by polarization. The reverse probability test works by interchanging the two kernels. The exact case is also consistent with the classical real-spectrum theorem for hyponormal operators.

For the translation problem $A$ and $B$ therefore commute. The damped group $e^{iaP}A^2$ is a continuous function of $A^2$ on $[0,1]$, with function $r^{1-ia/2}$ extended by zero. Approximate by polynomials. Every bounded operator commuting with $A^2$ commutes with $U(a)A^2$ and hence with $U(a)$ by dense range. Apply this twice, using $r^{1+ib/2}$ for $V(b)B^2$. This proves test 1.

## 5. Independent proof in the equal-algebra case

If $F\cdot M=G\cdot M$, $X$ preserves the algebra and the vector, hence commutes with its modular group. Then $X_s=X$ on the real line and the midpoint equality holds with a **unitary** $C=X$. Consequently $T=AB$ is normal, since $TT^*=T^*T$. The relation $TA=AT^*$ implies $T^*A=AT$ by the Fuglede–Putnam argument. To see this directly, $e^{zT^*} A e^{-zT}$ is entire, and equals
$$
e^{zT^*-\bar z T}\,A\,e^{\bar z T^*-zT}.
$$
The outer factors are unitary, so Liouville's theorem gives constancy. Differentiate at zero. This proves $BA^2=A^2B$ and the continuous recovery above finishes the proof. This route needs no general endomorphism strip criterion.

## 6. Limits and proof locations

The [energy-constrained estimate](Undamping.md) below gives a sharp rate for real translations, with examples satisfying the modular hypotheses. The probability inequality controls bounded kernels. Exponentially small high-energy components can conceal large real-time effects there. For instance in two dimensions choose two noncommuting rank-one projections $E,F$ and energies $P=nI+\pi E$, $Q=nI+\pi F$. The heat commutator tends to zero while the unit-time commutator has constant norm $4\|[E,F]\|$. This is an obstruction to **unrestricted** undamping. The two-dimensional example has no exact boost covariance. It is not an example of a standard modular inclusion.

* [OneSquare](formal/OneSquare.lean), [IntertwineHeat](formal/IntertwineHeat.lean), [NormalProduct](formal/NormalProduct.lean) and [RecoverHeat](formal/RecoverHeat.lean) check the separate equal-algebra argument in a complex operator algebra with a continuous functional calculus.
* [DampedPair](formal/DampedPair.lean), [LinearOrbit](formal/LinearOrbit.lean), [LogConvex](formal/LogConvex.lean), [Attenuation](formal/Attenuation.lean) and [Survival](formal/Survival.lean) prove (1) and the exact one-sided probability equivalence on the underlying real Hilbert space with complex structure.
* [OneInequality](formal/OneInequality.lean) and [OneInclusion](formal/OneInclusion.lean) assemble the implication including the strip uniqueness and norm argument. In these files `Spectrum` is a compact continuous calculus with the displayed damping and dense range properties. `Lift` requires the analytic scalar product data with the specified two evaluations and a contractive midpoint factor for the modular endomorphism. It does not assert equality of the two products there. The spectral theorem, modular strip criterion, three-lines estimate and identification of the real subspaces are external inputs.

This result concerns two specifically identified inclusions in the **same** state. The [curved example](Curvature.md) shows why consistency in each direction by itself is insufficient.
