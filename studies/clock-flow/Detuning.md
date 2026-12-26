# A line from two stationary responses

[Study 26](README.md) · [Finite bound](Distance.md) · [Continuum model](Continuum.md) · [Exact finite rivals](checks/detuning.py)

**Starting data.** There is no supplied line, sequence of intermediate readings, speed of travel or time variable in the data. There is a positive static law, two distinguishable endpoint sectors and a way to compare their responses to an energy offset. Under an extremal condition these data determine an entire *interval of mutually consistent quantum readings*. The conclusion is unique on a specified subspace. It is compatible with a stationary universe. Indeed its construction lives inside one.

Two limitations are central. An interval of mathematical projections still needs physical access to count as a usable clock. And no finite set of the response samples below can by itself certify the required asymptotic behavior.

## 1. A static condition

Let $H$ be a nonnegative self-adjoint operator, possibly unbounded. Let $W$ be an isometry from a finite-dimensional input space onto $\ker H$, and let the remaining spectrum be in $[\sigma^2,\infty)$ with $\sigma>0$. Two orthogonal projections $A,B$ have
$W^\dagger AW=aI$, $W^\dagger BW=bI$, $a,b>0$. Measure energies in units chosen for this test. Write
$$
M(\lambda)=W^\dagger B(H+\lambda^2 I)^{-1}AW,\qquad
\beta_n=n+\sigma+2,\qquad \lambda_n=\sqrt{\beta_n^2-\sigma^2}.
$$
These are coherent matrix elements, possibly obtained by tomography. A population or a phase-insensitive meter need not determine them. Suppose
$$
\limsup_{n\to\infty}\|\beta_n M(\lambda_n)\|^{1/n}\le e^{-1}. \tag{1}
$$
The condition is equivalent to a bound $D_z z^n$ for every $e^{-1}<z<1$, with a different constant allowed for each $z$. It holds, in particular, if the exponential decay distance
$$
\ell=-\log\limsup_{\lambda\to\infty}\|M(\lambda)\|^{1/\lambda}
$$
is at least one. For testing an arbitrary finite length $L>0$, apply the theorem to $L^2 H$ with $\sigma=L\sqrt{\gamma}$, where $\gamma$ is the original gap lower bound. This changes the numerical length unit. An intrinsic positive value of $\ell$ is an extremely strong property. A bounded $H$ has a convergent inverse-power expansion near infinity. Its response here cannot vanish identically because $\lambda^2 M(\lambda)\to abI$ at zero. Hence a bounded law has $\ell=0$. The finite version uses a different premise, zeros of low powers.

**Result.** Condition (1) implies
$$
ab\cosh^2\sigma\le (1-a)(1-b). \tag{2}
$$
With equality, each cut $x\in[0,1]$ has a uniquely determined vector prefix $L_x$ and complementary suffix $R_x$ mapping the input into the physical Hilbert space. They have $L_x+R_x=W$ and
$$
L_x^\dagger L_y=F(\min(x,y))I,\qquad
F(x)=\frac{a\cosh\sigma\cosh(\sigma x)}
{a\cosh\sigma\cosh(\sigma x)+(1-a)\cosh(\sigma(1-x))}. \tag{3}
$$
Here $L_0=AW$ and $R_1=BW$. Distinct consecutive increments are mutually orthogonal and have strictly positive weight. Thus there is a projection-valued interval on the space they span. Its canonical measure, energy levels and full visible spectral response are fixed. No coordinate or density is put into (1).

Distances, spectral filters and wave propagation have a long history. For comparison see [Friedman and Tillich on graph waves](https://msp.org/pjm/2004/216-2/pjm-v216-n2-p03-s.pdf) and [Coulhon and Sikora on heat and wave bounds](https://arxiv.org/abs/math/0609429). Here the tested response is compressed to the endpoint pieces of the ground code. We give the supporting argument because an implication for arbitrary signed matrix elements cannot simply be inferred from positivity of a heat kernel.

## 2. Why detuning separates two spectral filters

Use bounded spectral functions
$$
C_x=\cos(x\sqrt{H-\sigma^2 I}).
$$
The value at zero energy is $\cosh(\sigma x)$, defined by the even power series. This family is strongly continuous and self-adjoint, with $2C_x C_y=C_{x+y}+C_{x-y}$. It contracts on the orthogonal complement of the ground space. These facts follow from the spectral theorem. The dummy real argument $x$ is useful for factorizing the stationary data. No external dynamics are required to define $C_x$.

Fix two input vectors. Denote the corresponding endpoint pieces by $u=AWu_0$, $v=BWv_0$. Test real and imaginary parts separately and write $f(x)=\operatorname{Re}\langle C_x u,v\rangle$. It is continuous, even, and $|f(x)|\le K_0 e^{\sigma x}$ for $x\ge0$. The transform relation is
$$
\int_0^1 y^n\, y e^{\sigma\log y} f(-\log y)\,dy
=\beta_n\operatorname{Re}\langle (H+\lambda_n^2 I)^{-1}u,v\rangle. \tag{4}
$$
For a direct verification put $Y=(H+\lambda_n^2 I)^{-1}u$, $j(x)=\operatorname{Re}\langle C_xY,v\rangle$. The spectral theorem gives $j'(0)=0$ and $j''=\beta_n^2j-f$. Indeed $Y$ belongs to the operator domain, so the two derivatives can be taken on this vector. Both $j$ and $j'$ have bounds by constants depending on the sample times $e^{\sigma x}$ for $x\ge0$. Put $g=\beta_n j+j'$. Then $g'=\beta_n g-f$. The integrand in (4) is the derivative of $y^{n+2}e^{\sigma\log y}g(-\log y)$, which vanishes at the lower limit by the growth bound.

**Signed support lemma.** A continuous real $h$ on $[0,1]$ with $|\int y^j h(y)dy|\le A r^j$ for all $j\ge0$, $0<r<1$, vanishes for $y>r$. Here is an elementary argument. Suppose some $h(x)\ne0$ for $x>r$. Take $s$ the supremum of the nonzero set. Choose $r<z<x$, then $m$ so large that $(1+2m)(r/z)^m<1$. Pick a nonzero point $p>\max(z,ms/(m+1))$. Set
$$
Q(y)=(y/p)^m[1+m(1-y/p)].
$$
On the nonzero set $Q\ge0$. On $[0,1]$ it is at most one with equality only at $p$. To see this, consecutive polynomials in the index $m$, evaluated at $v=y/p$, differ by $(m+1)v^m(1-v)^2$. The first is $1-(1-v)^2$.

Change $h$ by the constant factor $h(p)$ so it is positive at $p$. Expanding one $Q$ at a time bounds $|\int Q^k h|$ by a constant times $\alpha^k$, $\alpha=(1+2m)(r/p)^m<1$. On the closed set where $h\le0$ we have $Q\le c<1$, with $c\ge0$. For $\max(c,\alpha)<\eta<1$,
$$
0<\eta^k\int (Q-\eta)_+|h|
\le \int Q^k h+c^k\int |h|.
$$
Divide by $\eta^k$ and take the limit to get a contradiction.

Apply the lemma to the continuous damped function in (4), assigning zero at $y=0$. For each $x<1$ with $x\ge0$, choose $e^{-1}<r<e^{-x}$. Continuity and evenness give
$$
W^\dagger B C_x A W=0,\qquad |x|\le1. \tag{5}
$$
This includes the two ends of the filter interval. Conversely (5) implies (1) by integrating the remaining tail of (4). The proof uses no assumption of a positive cross-response.

[MomentPeak](formal/MomentPeak.lean), [MomentBound](formal/MomentBound.lean), [Isolate](formal/Isolate.lean), [SignedSupport](formal/SignedSupport.lean), [Damped](formal/Damped.lean) and [StaticSamples](formal/StaticSamples.lean) verify the estimates, limit, and actual transform integral. [Detuning](formal/Detuning.lean) starts from the resolvent vector equation, weak derivatives, growth and sample bounds and proves separation. The unbounded operator spectral calculus supplying those hypotheses is a written step.


## 3. Reconstruction with no intermediate position supplied

For a unit input use the same vector at both ends, and abbreviate $w=Wu_0$. Set $K=\cosh\sigma$, $D=1+a\sinh^2\sigma$, $e=u-aw$, $U(x)=\cosh(\sigma x)-(1-a)\tanh\sigma\sinh(\sigma x)$. In [Continuum](Continuum.md) this $U$ is called $R$. The following is exactly the endpoint shortfall:
$$
\|D(w-v)-K C_1u\|^2 + K^2\big(\|e\|^2-\|C_1e\|^2\big)
=D\big((1-a)(1-b)-abK^2\big).
$$
Expand the norms, using (5) and $C_1w=Kw$. Since $e$ is orthogonal to the whole ground space, both terms on the left are nonnegative. This proves (2).

At equality $D(w-v)=K C_1u$ and $\|C_1e\|=\|e\|$. Also
$$
\|C_x e-C_1C_{1-x}e\|^2=
(\|e\|^2-\|C_1e\|^2)-
(\|C_{1-x}e\|^2-\|C_1C_{1-x}e\|^2).
$$
This follows from the cosine product law. The first difference is zero. The second is nonnegative on the excited space, so the vector on the left vanishes. Substituting $e=u-aw$ gives the exact split
$$
L_x=\frac{C_x AW}{U(x)},\qquad
R_x=\frac{D\, C_{1-x} BW}{K U(x)},\qquad L_x+R_x=W.
$$
For $0\le x\le y\le1$, $L_x^\dagger R_y=0$ since $x+(1-y)$ and $x-(1-y)$ lie in the zero interval (5). Therefore $L_x^\dagger L_y=L_x^\dagger W=F(x)I$. This proves (3) on arbitrary inputs, with independent complex test vectors in (5).

It follows that the map from the constant function to $W$ and from the indicator of each prefix to $L_x$ is isometric on step functions with the measure in [Continuum](Continuum.md), tensored with the input space. The last atom belongs to the constant function and to no prefix. Complete the isometry. Conjugating multiplication by indicator functions gives a countably additive family of orthogonal projections on this subspace. All intermediate cuts now exist as operators. Every nonempty open bin has positive mass since $F'>0$. This forces infinitely many linearly independent vectors.

**Uniqueness for a specified physical test.** Any projection that accepts $C_x AW$ and kills $C_{1-x}BW$ gives exactly $L_x$ on the code. If it accepts all earlier left filters and kills all later right filters, it agrees with the prefix projection throughout the occupied interval. Indeed it fixes $L_y$ for $y\le x$ and takes $L_y=W-R_y$ to $L_x$ for $y\ge x$. Two such families can differ on unrelated sectors. Arbitrarily chosen quantum readings need not satisfy this locality condition. This is the extra evidence that breaks the reader ambiguity in the restricted model.

[WavePair](formal/WavePair.lean), [WaveBound](formal/WaveBound.lean), [Intermediate](formal/Intermediate.lean) and [ContinuumCuts](formal/ContinuumCuts.lean) prove these identities on vectors, uniqueness on a prepared state, orthogonality, positive bin weights, and the impossibility in any finite dimension. They use the real inner product, applicable to the real part of complex amplitudes. The full code extension and completion are written arguments.

## 4. The visible operator and a prediction at other detunings

In the excited spectral measure of $AW$, equality in the contraction forces support on
$\lambda_j^*=\sigma^2+j^2\pi^2$ for $j=0,1,\ldots$, since $\cos^2\sqrt{\lambda-\sigma^2}=1$ there. The same is true for $BW$, by the split. Denote the spectral projections by $E_j$. On them $E_j BW=-(-1)^j(K/D) E_j AW$. Thus $L_x$ has, apart from its scalar factor, a cosine series of vector coefficients $E_j AW$ plus the ground term $a\cosh(\sigma x)W$. Every such coefficient is in the closed span of $W,L_x$ by cosine orthogonality. The series converges uniformly in norm on these finite-dimensional inputs by orthogonality of the spectral components. This span reduces $H$.

Taking cosine coefficients of (5) gives
$$
W^\dagger A E_j AW=\frac{\rho(0)\epsilon_j}{\lambda_j^*}I,\qquad
\rho(0)=a(1-a)\sigma\tanh\sigma,\qquad
\epsilon_0=1,\ \epsilon_j=2\ (j>0).
$$
Indeed $\int_0^1\cosh(\sigma x)\cos(j\pi x)dx=(-1)^j\sigma\sinh\sigma/\lambda_j^*$. These are precisely the coefficients of the first atom for the operator constructed in [Continuum](Continuum.md). Its normalized prefix functions map to the reconstructed prefixes by the same isometry, as can also be seen from their individual cosine coefficients. This determines the whole restricted energy operator, with the input as a multiplicity. Other orthogonal modes need not be visible.

A direct prediction follows. Let $z>0$, $\omega=\sqrt{\sigma^2+z}$. For the two columns $AW,BW$, compress $(H+zI)^{-1}$ to their matrix elements. The $2\times 2$ scalar matrix, tensored with input identity, must be
$$
\frac1z
\begin{pmatrix}
a-\rho(0)\coth\omega/\omega & ab\,\sigma\sinh\sigma/(\omega\sinh\omega)\\
ab\,\sigma\sinh\sigma/(\omega\sinh\omega)& b-\rho(1)\coth\omega/\omega
\end{pmatrix},\quad
\rho(1)=b(1-b)\sigma\tanh\sigma. \tag{6}
$$
To sum the series, split $1/[\lambda_j^*(\lambda_j^*+z)]$ into the difference of the two inverses divided by $z$. Evaluate the cosine series of $\cosh(\omega x)$ at $x=0$ and $1$ using the coefficient integral above. The sums with and without alternating signs are $1/(\omega\sinh\omega)$ and $\coth\omega/\omega$. The coefficients decay quadratically, so endpoint evaluation is legitimate. The constructed continuum realizes (6) and has exponential distance exactly one. Its interior profile cannot be replaced by a translated uniform density while keeping the hypotheses.

## 5. The finite-experiment obstruction

**Any finite list of these endpoint response tests can be imitated exactly in finite dimension.** Here the list can include all overlaps and all branches of a finite adaptive computation using the stated resolvents and projections. This does not promise to keep arbitrary additional physical locality rules.

Choose $0<\tau\le\min z_i$ for the finitely many positive shifts. Use the bounded strictly positive operator $K=(H+\tau I)^{-1}$, where strict positivity means positive expectation on every nonzero vector. Let $S$ be the finite span of a basis of the input code and every vector used or produced in the tests, including the projected endpoint inputs. Include images under $A,B$ of the spanning list. Since $A,B$ are orthogonal projections, this makes $S$ invariant under them. Put
$$
K_S=P_S K|_S,\qquad H_S=K_S^{-1}-\tau I .
$$
No unbounded operator is compressed. $K_S$ is positive definite and preserves the ground eigenspace at $1/\tau$. On its complement it is bounded by $1/(\sigma^2+\tau)$, so $H_S\ge0$ has the same gap **lower bound**. To keep the exact first energy one may include the corresponding eigenvectors when present, or append an unobserved mode at that energy when only the lower bound is specified.

If $y=(H+zI)^{-1}x$ was tested then $x,y\in S$ and $y+(z-\tau)Ky=Kx$. Project onto $S$. The same equation holds with $K_S$, and has a unique solution because $z-\tau\ge0$. Hence the experiment on $H_S$ gives exactly the original vectors, coherences and probabilities. The finite model has zero exponential distance. This proves the obstruction even for a noiseless finite list, and explains why numerical agreement with (6) cannot establish (1).

[Compressed](formal/Compressed.lean) and [FiniteMimic](formal/FiniteMimic.lean) verify compression, the preserved quadratic bound, the dimension bound and uniqueness of all listed responses. [The numerical reconstruction](checks/detuning.py) uses divided differences of (6) to construct Gram matrices of the original vectors and their resolvent images without truncating the energy series. It includes the first excited level. The output covers nine finite models and a withheld large detuning. A large ratio of small cross-responses should not be mistaken for a large absolute signal.
