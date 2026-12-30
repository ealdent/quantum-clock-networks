# A continuous clock with prescribed observations and a bounded Hamiltonian

**Candidate result.** Every finite observer experiment of the form below can be reproduced exactly on a clock with no recurrences of its reading ray. This includes all the internal spectra in [the inverse theorem](KRYLOV.md), any number of additional observer directions, and the four-level regimes of [the bandwidth theorem](BANDWIDTH.md). A sharp formula gives the least upper energy for the **whole system**. The construction works with smooth positive densities and an arbitrarily small increase above that least energy.

Two experiments are called equal here if they have the same inner products, ground overlaps and compressed energy matrix on the finite observer space, with the same specified powers of the reading vector. In particular the entire limiting projected evolution agrees at every duration. One can still distinguish the two systems by other observations, such as a repeated occurrence of the exact reading itself or higher moments. The new comparison encodes the chosen density. A change of that density generally changes the comparison.

[How the observer works](COMPARISON.md) · [Joint cost of selection and high derivatives](DERIVATIVES.md)

## 1. The energy bound

Let $H\ge0$ have simple normalized ground vector $g$ at zero and let the finite-dimensional space $\mathcal S\subset\operatorname{Dom}H$ contain the unit reading $f$ and its first $k$ powers under $H$, $k\ge0$. Write $P$ for projection onto $\mathcal S$, $h=PH|_{\mathcal S}$, $p=\|Pg\|^2$, $d=Pg/\sqrt p$, $\alpha=|\langle g,f\rangle|^2>0$, and assume $0<p<1$. Put
$$
       G=I-pdd^*,\qquad J=h
$$
in orthonormal coordinates on $\mathcal S$. Both matrices are strictly positive. They are the Gram and energy matrices of the parts of the vectors orthogonal to $g$. The least possible upper energy preserving this data is
$$
        \boxed{\quad B_*=\lambda_{\max}(G^{-1/2}JG^{-1/2}).\quad}
 \tag{1}
$$
For this section energies are in any chosen unit. For an interval of length $|t|$ one can multiply all energy variables by $|t|/\hbar$ and use the dimensionless convention below.

**Necessity** follows from $J\le B G$ under an upper energy $B$, applied to the excited components. **Finite sufficiency** follows by retaining the ground and replacing the excited space with just the span of the excited components, compressing the Hamiltonian there. This preserves the powers that belong to the given space. Indeed when $H^j f$ and $H^{j+1} f$ were both retained, applying the compressed operator to the first gives the second. An explicit version is (5) of [the inverse theorem](KRYLOV.md). The excited span has dimension $\dim\mathcal S$ because $G>0$.

In an eigenbasis of $J$ with eigenvalues $e_i<B$ and $q_i=|d_i|^2$ the condition is equivalent to
$$
     p\sum_i q_i \frac{B}{B-e_i}\le1
     \quad\Longleftrightarrow\quad
     \sum_i q_i \frac{e_i}{B-e_i}\le\frac{1-p}{p}.
 \tag{2}
$$
This follows by conjugating $B I-J\ge Bpdd^*$ by $(B I-J)^{-1/2}$. An energy exactly at the ceiling must have zero $q_i$. Such directions are omitted in (2) but still enter the operator inequality. A limit from larger $B$ gives the same conclusion. For a strict upper matrix inequality all energies are below $B$ and (2) is strict.

## 2. A scalar continuous realization with any finite observer dimension

Take any $B>B_*$ or $B=\infty$. We construct on $\mathbb C g\oplus L^2((0,B),w(x)\,dx)$ the Hamiltonian which multiplies by energy $x$, including energy zero on $g$. Choose the phase of the reading to make $\langle g,f\rangle=\sqrt\alpha$. Then
$$
  f(0)=\sqrt\alpha,\qquad f(x)=\sqrt\alpha\,e^{-x/2}
$$
will work with a smooth $w$ bounded above and below by strictly positive constants. The constants can depend on the finite experiment and $B$.

**Proof.** Start a basis of $\mathcal S$ with $f,Hf,\ldots,H^k f$, then complete it arbitrarily. The powers are independent under these hypotheses. A first dependence would give a finite invariant space containing $f$, hence its nonzero ground component and $g$, contrary to $p<1$. Change $G,J$ by the corresponding congruence, holding the given ground components aside. In this basis
$$
          J_{ij}=G_{i,j+1}, \qquad 0\le j<k,\quad\text{all }i .
 \tag{3}
$$
Work in the real vector space $\mathcal L$ of pairs of Hermitian matrices satisfying (3). The conditions $G,J>0$, $J<BG$ are open in $\mathcal L$. Drop the last condition when $B=\infty$.

1. **Finite rows.** Every pair in this open set has a factorization $G=R^*R$, $J=R^*\operatorname{diag}(x_\ell) R$ with $R$ square invertible and $0<x_\ell<B$, by diagonalizing $G^{-1/2}J G^{-1/2}$. Equation (3) and invertibility of $R^*$ force each row to have the form $(a,ax,\ldots,ax^k,b_1,\ldots,b_j)$ at its node $x$. Thus the pair is a sum of $(r^*r,x r^*r)$ for these rows $r$. The letter $j$ here counts extra directions.
2. **Rows with first coordinate one.** If $a\ne0$, divide the row by $a$ and use the positive weight $|a|^2$. Rows with $a=0$ are limits of such weighted rows, by taking a small nonzero $a$ in the first block before normalizing. The linear span of the normalized atomic pairs therefore contains the open set above since linear subspaces are closed in finite dimension. It equals $\mathcal L$. Choose a basis of normalized atomic pairs with distinct nodes, perturbing the nodes slightly if necessary. Independence is open.
3. **Leave room for exact corrections.** Subtract a small positive coefficient times each of these basis pairs from the target so the remainder still satisfies all strict inequalities. Factor the remainder as in step 1. Approximate its rows by normalized weighted ones as in step 2 with all nodes distinct, avoiding the basis nodes. The approximation can be as accurate as desired. Since the basis is fixed, the corrections in its coefficients can be made smaller than half the amount set aside. This gives a representation with strictly positive weights, distinct nodes and a basis among the terms.
4. **Replace each point by a smooth density.** Choose smooth compactly supported functions $z_1(x),\ldots,z_j(x)$ equal to the normalized extra row entries on disjoint neighborhoods of each node. Write $r(x)=(1,x,\ldots,x^k,z_1(x),\ldots,z_j(x))$. Integrate $(r^*r,x r^*r)$ against a narrow smooth unit bump inside each neighborhood. These pairs still lie in $\mathcal L$ and tend to the previous atoms. Add a background $\epsilon e^{-x}\,dx$. Its pair is finite, even for $B=\infty$. The chosen basis remains invertible for narrow bumps. Solve the linear system in those basis coefficients, keeping the other coefficients unchanged. For sufficiently small widths and $\epsilon>0$ they are all positive by continuity, and the desired two matrices are obtained **exactly**.
5. **Read as wave functions.** Call the resulting density $\eta$. Set $w=e^x\eta/\alpha$. The lower bound follows from the background, the upper from compact support of the finitely many bumps. Use $f(x)r(x)$ as the row of excited components of all the basis vectors and restore their given ground components. The first block is exactly the sequence of powers of $f$. The maps preserve all the required data. The next power leaves this chosen space, since on a subinterval outside the compact supports a degree $k+1$ monomial cannot be a combination of lower powers. This last statement concerns the choice of which powers were specified. If further powers must be preserved, include them in the first block.

This proves the continuous result by a linear correction of finitely many weights. The strict inequality $B>B_*$ is also necessary for such a continuous realization on $(0,B)$ because every nonzero excited vector has mean energy strictly below $B$.


## 3. Why this also gives a comparison clock

In the continuous model put one unit of reference measure at zero. Use the projection onto functions of $x+y$ in the two-copy space as in [the comparison theorem](COMPARISON.md). All the arguments there for a weighted half-line apply when $B=\infty$. For finite $B$ the two legs meeting the ground see only the sums below $B$. We check that the missing legs above $B$ create no extra solutions.

Write a passing vector as $(A,u)$, so $u(x)u(y)=F(x+y)$ a.e. on $(0,B)^2$. The density of the continuous convolution is bounded below on every compact subinterval of $(0,2B)$, so $F$ is locally integrable there. If $u\ne0$, integrate against a smooth test function of $y$ with compact support and nonzero pairing with $u$. This gives a smooth representative of $u$ by convolution. The difference of the two partial derivatives annihilates $F(x+y)$ as a distribution. Hence $u'(x)u(y)=u(x)u'(y)$ throughout the open square. Fixing one nonzero value gives $u(x)=C e^{-zx}$. The ground legs on $0<x+y<B$ force $C=A$. Thus $g$ is again the only ray with no continuous part, and the other solutions have **all** complex $z$ allowed.

At $g$ the linearized test forces the continuous component to vanish, since it is zero at all interior splits and agrees with a ground leg below $B$. At $(1,e^{-zx})$ the interior equation for a variation $(D,v)$ makes $e^{zx}v(x)+e^{zy}v(y)$ a function of the sum. Integration against a smooth test function of integral one and the same derivative argument give $v(x)=(a+bx)e^{-zx}$. The legs force $a=D$. Thus the space of variations at the reading is exactly $\operatorname{span}(f,Hf)$.

Selecting a fixed ground probability $\alpha\in(0,1)$ fixes $\operatorname{Re} z$ by
$$
     \int_0^B e^{-2x\operatorname{Re}z}w(x)\,dx=(1-\alpha)/\alpha.
$$
For finite $B$ the left side decreases continuously from infinity to zero on the entire real axis. In our realization the answer is $1/2$. Varying $\operatorname{Im} z$ gives a line with no repetitions, since the frequencies fill an interval. Exactly as in [section 7 of the comparison theorem](COMPARISON.md#7-how-special-is-this-example), the [ruler theorem](RULER.md) and the nonzero finite mean imply that comparison-preserving complex-linear unitaries act on this line only by translations. The atom supplies a phase convention and the Fourier uniqueness theorem gives density of the span. This identifies the translation group up to global phase. It supplies neither the extra observer directions nor a choice of time origin.

## 4. What a fixed upper energy buys

Use dimensionless energies from now on. Write $\beta=\alpha/p$, $\epsilon=(1-p)/p$. Take $k=1$ but allow any extra directions. The observed state after projecting $g$ is $d$. Perfect distinction at interval one means $\sum q_i e^{ie_i}=0$. Let $B$ bound the whole Hamiltonian. Then
$$
\begin{array}{c|c}
\text{condition}&\text{exact requirement for perfect distinction}\\ \hline
0<\beta<1/2 & B>\pi+\pi/(2\epsilon)\\[2pt]
\beta=1/2 & B>\max(2\pi,\ \pi+\pi/(2\epsilon)).
\end{array}
\tag{4}
$$
In particular the infimum jumps at $1/2$ if $p<2/3$. This is distinct from the flat intervals for [a bound just on the internal width](BANDWIDTH.md). Both rows hold for finite realizations and for the continuous comparison clocks of section 3. For $\beta>1/2$ both lower bounds still apply. See [the high overlap regime](DERIVATIVES.md) for the asymptotic solution there.

**Lower bound.** Put $s=\min_i e_i>0$ and $X=e_i-s$ with probabilities $q_i$. The phases cannot lie in an open semicircle, so some occupied $X\ge\pi$ and $B>\pi$. For $0\le x<B$,
$$
 \frac{(B-\pi)x}{B-x}\ \ge\
 \frac\pi2(1-\cos x)-\frac{B}{B-\pi}\sin x .
\tag{5}
$$
Below $\pi$ this follows from $x\ge\pi(1-\cos x)/2-\sin x$ and $x(\pi-x)\le\pi\sin x$. The latter follows by integrating $\cos x\ge1-2x/\pi$ up to $\pi/2$ and reflecting. Above $\pi$ the left side is convex with tangent $\pi+B(x-\pi)/(B-\pi)$ at $\pi$, and $-\sin x\le x-\pi$. Average (5), increase $X$ strictly to $X+s$, and use (2). This proves $(B-\pi)\epsilon>\pi/2$, even if unoccupied levels touch $B$. For $\beta\ge1/2$, the mixed first moment also requires a width strictly greater than $2\pi$ by [the width certificate](BANDWIDTH.md#2-a-global-certificate-and-two-elementary-cases).

**Construction.** If $\beta<1/2$, take internal gaps $(0,\pi,0)$ with $d=(1,1,0)/\sqrt2$. At $s=0$ the average in (2) is $\pi/[2(B-\pi)]<\epsilon$. For small $s>0$ it stays strictly smaller. With $b=\sqrt\beta$, the first two components of the unit reading can be
$$
       c_1=\sqrt2 b(1+s/\pi),\qquad c_2=-\sqrt2 b\,s/\pi .
$$
Their squared norm is less than one for small $s$. Use the third component to complete it. These give $d^*c=b$ and $d^*h c=0$. The [finite extension](KRYLOV.md) now works with room at the ceiling. At $\beta=1/2$ and $B$ above both bounds, put arbitrarily small mass at a gap in $(2\pi,\min(3\pi,B))$ and adjust the pair as in [the width certificate](BANDWIDTH.md#2-a-global-certificate-and-two-elementary-cases). This keeps zero complex mean and gives $1-(\mathbb E X)^2/\mathbb E X^2>1/2$. Take $s>0$ small. Strictness persists for $X+s$ and for (2). Project $d$ onto $(hd)^\perp$, rescale to give $d^*c=b$ and complete the norm in an unused direction of energy $s$ with zero population. Both constructions lift by sections 1–3.

## 5. Earlier results and checks

* Matrix moment representation, quadrature and finite-atomic replacement have a large literature. Compare [Curto et al.](https://arxiv.org/abs/2209.01630) [C280-1], [Mädler and Schmüdgen](https://www.sciencedirect.com/science/article/pii/S0022247X24004918) [C280-4] and [Zalar and Zobovič](https://arxiv.org/abs/2511.19247) [C281-4]. [Di Dio](https://doi.org/10.1007/s00013-025-02175-1) [C261-1] gives a general treatment of representing densities. Neither the generalized eigenvalue formula nor smoothing inside a finite-dimensional moment cone is claimed as new. The relevant extra property here is a *single scalar energy coordinate* supporting a full positive smooth reading density, fixed atom, all mixed data, a comparison and an arbitrarily tight whole-system bound at once.
* The speed-limit ingredient is [Margolus and Levitin](https://arxiv.org/abs/quant-ph/9710043). The additional reciprocal budget arises by simultaneously projecting the stationary ground and imposing the ceiling on its extension. Priority of this combination and (4) remains provisional.
* Lean verifies the ceiling criterion for the real finite extension, the scalar inequality, strict lower bound and complete first row of (4) in spectral coordinates. See [AmbientForm](ModularTime/AmbientForm.lean), [AmbientOperator](ModularTime/AmbientOperator.lean), [Reciprocal](ModularTime/Reciprocal.lean), [AmbientPrice](ModularTime/AmbientPrice.lean), [FreeLevel](ModularTime/FreeLevel.lean), [Funded](ModularTime/Funded.lean) and [`Ambient.exact_cost`](ModularTime/CapLaw.lean) in `ModularTime.Krylov.Bandwidth`. The complex operator argument, continuous realization, bounded interval decoding and second row construction are written proofs. [Numerical checks](verification/derivatives.py) include the spectrum of the full extension.

