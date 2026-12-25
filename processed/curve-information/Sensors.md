# What a local sensitivity budget can encode

The unknown parameter has a specified prior. Bounds on how fast the signal may change now lead to **attainable** limits on information. The Gaussian and periodic results solve different design problems from the optimization over freely selected priors in [Curves.md](Curves.md).

All information below is in nats. The root fidelity is $f(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$. The Bures angle is $d_B=\arccos f$. For a smooth constant-rank state model the symmetric logarithmic derivative quantum Fisher metric $F$ is four times the squared infinitesimal Bures speed. At rank changes use the metric derivative directly. Hereafter $F$ denotes **four times the squared metric speed**, as a quadratic form wherever it exists. This convention matters on singular families. We allow arbitrary separable output spaces and use $\chi=\int D(\rho_x\Vert\bar\rho)\,d\mu(x)$.

## 1. The scalar comparison on a continuum

**Theorem 2.** Suppose $X$ is a compact metric space with covering numbers $N(r)\le C r^{-d}$ for $0<r<1$, $d>0$. Let $x\mapsto\rho_x$ be Hölder in Bures angle with exponent $\alpha>0$. For every Borel prior $\mu$ there exists a map into a separable real Hilbert sphere, with unit vectors $v(x)$, such that

$$
\langle v(x),v(y)\rangle \ge f(\rho_x,\rho_y),\qquad
S\left(\int v(x)v(x)^\top\,d\mu(x)\right)\ge\chi .
$$

This holds on the whole space, including points of zero prior mass. It preserves upper bounds on pairwise Bures angles and their metric speeds. The real representation eliminates any additional phase term in the speed.

**Proof.** Use finite nets of vanishing mesh and a Borel nearest-neighbor representative on each net. Push $\mu$ to the net. Apply [Theorem 1](Fidelity.md) with the complete set of lower bounds. The conclusion for zero weights follows by positive approximation. Pull the real unit vectors back as step functions $v_m$. Their chord lengths are bounded by $C'(\mathrm{dist}(x,y)+2r_m)^\alpha$. Thus the scalar kernels $k_m(x,y)=\langle v_m(x),v_m(y)\rangle$ have a uniformly convergent subsequence, by diagonal extraction on a countable dense set followed by the displayed modulus. The limit is positive definite with diagonal one and has the required lower bounds. Complete the span of formal point vectors with this inner product, quotienting by the null space. Continuity and separability follow from the same modulus.

The nonzero eigenvalues of the vector average coincide with those of the scalar kernel integral operator on $L^2(\mu)$ by the two orders of the synthesis operator product. Uniform kernel convergence implies operator norm convergence and hence convergence of each ordered eigenvalue. Entropy passes to the limit as follows. Cover the *net points* by at most $C''r^{-d}$ balls of radius $r$ with centers in that net, using a cover of $X$ at radius $r/2$. Projection onto the span of their vectors loses at most $C'''r^{2\alpha}$ of the trace, uniformly in $m$. Thus $\sum_{j>k}\lambda_j=O(k^{-2\alpha/d})$, so $\lambda_j=O(j^{-1-2\alpha/d})$ by monotonicity. This gives a summable entropy majorant. The original step states converge uniformly in trace norm, so Fatou and lower semicontinuity of relative entropy give $\chi\le\liminf_m\chi_m$. This proves the claim. ∎

For a fixed prior on a compact parameter space with a prescribed Hölder modulus this proof also gives existence of an optimal real kernel. Apply the same compactness argument to a maximizing sequence using Theorem 2. When the constraints are linear lower bounds on this kernel, maximizing its entropy is a convex problem. For full-support priors the optimal continuous kernel is unique by strict concavity and continuity.

## 2. A quantum information bound for Bayesian estimation

Let $X\in\mathbb R^d$ have density $p$, covariance $\Sigma>0$, and $\sqrt p\in H^1(\mathbb R^d)$. Define $J_p=4\int(\nabla\sqrt p)(\nabla\sqrt p)^\top dx$, and $\bar F=\int p F\,dx$. Assume the model is locally Lipschitz in Bures angle, has the stated metric speeds almost everywhere and $\bar F$ is finite. Write $\gamma$ for the Gaussian with the same mean and covariance. Let

$$
a_j=\lambda_j\left(\Sigma^{1/2}(J_p+\bar F)\Sigma^{1/2}\right),\qquad
g(s)=(s+1)\log(s+1)-s\log s .
$$

The $a_j$ are at least one by the classical information inequality, obtained by integrating by parts against centered coordinates and applying Cauchy–Schwarz.

**Theorem 3.** For finite $D(p\Vert\gamma)$,

$$
\boxed{\displaystyle
\chi + D(p\Vert\gamma) \ \le\ \sum_{j=1}^d
g\left(\frac{\sqrt{a_j}-1}{2}\right).} \tag{3}
$$

In particular, for a Gaussian prior and an average quantum Fisher budget $\bar F\preceq Q$, the **exact supremum** of $\chi$ is

$$
\boxed{\displaystyle
C_{\rm G}=\sum_{j=1}^d g\left(\frac{\sqrt{1+s_j}-1}{2}\right),\qquad
s_j=\lambda_j(\Sigma^{1/2}Q\Sigma^{1/2}).}
$$

The maximum is attained even under the stronger pointwise budget $F(x)\preceq Q$. No commutativity or compatibility of possible sensor readouts is assumed in the upper bound.

### Proof

First suppose $\sqrt p$ has compact support. Whiten and rotate coordinates so that the mean is zero, covariance is identity and the combined information matrix is diagonal with entries $a_j$. Apply Theorem 2 on a box containing the support in its interior. Write $\Psi(x)=\sqrt{p(x)}v(x)$ and extend by zero. This is a normalized vector in $L^2(\mathbb R^d)\otimes\mathcal H$. Lipschitz maps into Hilbert space have almost everywhere strong directional derivatives along coordinate lines, by the one-dimensional Hilbert-valued differentiation theorem and Fubini. The derivative of $v$ is orthogonal to $v$. The pointwise comparison gives $4\|\partial_j v\|^2\le F_{jj}$. Thus

$$
\int\|\partial_j\Psi\|^2
=\int|\partial_j\sqrt p|^2+\int p\|\partial_jv\|^2\ \le\ a_j/4 .
$$

Let $R$ be the reduced density on the **parameter** factor. Its entropy equals that of the signal factor by Schmidt decomposition, hence $S(R)\ge\chi$. The position distribution of $R$ is $p$. In units $[X_j,P_j]=i$ it has $\langle X_j^2\rangle=1$ and $\langle P_j^2\rangle\le a_j/4$ as quadratic forms.

For each coordinate use the oscillator number operator

$$
N_j=\tfrac12(\omega_j X_j^2+P_j^2/\omega_j-1),\qquad
\omega_j=\sqrt{a_j}/2.
$$

Its mean is at most $n_j=(\sqrt{a_j}-1)/2$. The product thermal state $\tau$ with mean occupations $n_j$ has position distribution $\gamma$ because $(n_j+1/2)/\omega_j=1$. The geometric thermal eigenvalues give $-\mathrm{Tr}\,R\log\tau\le\sum_j g(n_j)$. If $n_j=0$ the corresponding mode has zero number expectation and is supported on the vacuum. The same calculation can be made on that support. Data processing under position measurement gives

$$
D(p\Vert\gamma)\le D(R\Vert\tau)
=-S(R)-\mathrm{Tr}\,R\log\tau\le\sum_j g(n_j)-\chi .
$$

The energy bound ensures finite entropy, for example by dephasing in the number basis and using classical maximum entropy for the geometric distribution. For unbounded support multiply $\sqrt p$ by a smooth cutoff equal to one on radius $m$, zero outside $2m$, gradient bounded by $C/m$, then renormalize. The square roots converge in $H^1$, covariance and mean converge by the finite second moment, and the average $F$ converges by dominated convergence. Lower semicontinuity for $D(p\Vert\gamma)$ and Fatou for the weighted signal divergences pass (3) to the limit.

**Attainment.** With Gaussian prior, whiten and diagonalize $Q$ in the new coordinates. Take the product of translated real unit wavefunctions whose squared amplitudes are the normal densities of variance one and means $\sqrt{s_j}\,x_j$. The root overlap is $\exp(-\sum_j s_j(x_j-y_j)^2/8)$, so the pointwise metric is exactly the budget. The parameter density kernel for each coordinate is

$$
R_j(x,y)=(2\pi)^{-1/2}\exp\left[-(x^2+y^2)/4-s_j(x-y)^2/8\right].
$$

This is precisely the above oscillator thermal kernel by Mehler's identity, or by Fourier transforming in $x-y$ at fixed midpoint to get a centered Gaussian Wigner density with variances $1,(1+s_j)/4$ and zero cross covariance. Equality follows. Monotonicity in the matrix budget follows by eigenvalue monotonicity and monotonicity of $g$. ∎

### Operational comparison

The known classical Efroimovich bound [1] with measurement Fisher information bounded by the quantum metric gives $I(X;Y)+D(p\Vert\gamma)\le\frac12\sum_j\log a_j$. For the Gaussian prior it is attained **by the same signals**, measured in position, yielding additive unit Gaussian noise on the scaled inputs. The maximum information from a fixed readout of one signal is therefore exactly $\frac12\sum_j\log(1+s_j)$. The classical side also follows by applying the entropy–Fisher inequality to posterior densities, averaging by concavity of log determinant and using the score identity for the mean posterior Fisher matrix. For general outcomes pass through finite measurable partitions. The bound on each measurement Fisher matrix follows from contraction of root fidelity and differentiating square-root probabilities.

For a single direction put $n=(\sqrt{1+s}-1)/2$. The optimized Holevo advantage over this optimized readout is $g(n)-\log(2n+1)$. Its derivative for $n>0$ is $\log(1+1/n)-2/(2n+1)>0$ by the strict midpoint bound for the integral of $1/x$ over $[n,n+1]$. Its limit is $1-\log2$, about **0.4427 bits per direction**. This is a difference between two design optima at the same sensitivity. It does not cap the gap for every given suboptimal encoding. The Holevo rate has its coding interpretation for a memoryless classical-to-quantum channel and joint decoding of long codewords, not as a guarantee for estimating a single parameter draw.

At small $s$, $C_{\rm G}\sim(s/4)\log(1/s)$ for one direction and the one-readout maximum is asymptotic to $s/2$. No weak-signal expansion was used to derive either finite-$s$ optimum. For $s=1$ the answers are about 0.798 bits and 0.500 bits. A fixed dimension, bandwidth, energy spectrum or allowed measurement class may lower the feasible rates.

## 3. Compact parameter manifolds, including a phase

Let $M$ be a closed connected Riemannian manifold of dimension $d>0$ with uniform probability volume $\mu$. Write $\lambda_k$ for the eigenvalues of the nonnegative Laplacian $\Delta$, counting multiplicity and starting with zero. Require a Lipschitz signal map with average metric energy $\frac14\int\mathrm{tr}_g F\,d\mu\le E$. The trace uses an orthonormal tangent frame.

**Theorem 4.** With $Z(t)=\sum_k e^{-t\lambda_k}$,

$$
\chi\le\inf_{t>0}\{tE+\log Z(t)\}. \tag{4}
$$

This is exact on **every compact homogeneous Riemannian manifold** at every energy, even if the average trace constraint is imposed pointwise. On a circle of circumference $L$ with Bures speed at most one the optimum for uniform coordinate is obtained with $E=1$ and $\lambda_k=(2\pi k/L)^2$, $k\in\mathbb Z$.

**Proof.** Theorem 2 gives a real vector map with no larger speeds. Its parameter density $R$ on $L^2(\mu)$ has $\mathrm{Tr}\,R\Delta=\int|\nabla v|^2\,d\mu\le E$ by spectral expansion in the Dirichlet form domain. Apply the Gibbs inequality with $t\Delta$. For $E>0$ the minimizing $t$ is uniquely determined by $-(\log Z)'(t)=E$. The mean decreases strictly by the spectral variance, tends to zero at infinity and diverges at zero. For $E=0$ use a constant signal.

Choose real orthonormal eigenfunctions $\phi_k$ in $L^2(\mu)$. By transitivity the heat kernel diagonal $\sum e^{-t\lambda_k}\phi_k(x)^2$ is constant, necessarily $Z(t)$. Then

$$
v(x)=Z(t)^{-1/2}(e^{-t\lambda_k/2}\phi_k(x))_k
$$

is a unit vector at each point. It has the Gibbs spectrum as average, with constant local energy by isometry invariance. This proves equality. Its kernel is the normalized heat kernel. For an arbitrary trace budget on a homogeneous space the assertion is about the sum of directional sensitivities. An anisotropic collection of individual derivative constraints can be more restrictive. ∎

On a circle, writing $q_k=e^{-t(2\pi k/L)^2}/Z(t)$, the complex representation is $\sum_k\sqrt{q_k}e^{2\pi ikx/L}|k\rangle$. This is a discrete Gaussian distribution over Fourier indices. The theorem compares it with *all* mixed and possibly noncovariant encodings with the stated budget. A periodic family with an arbitrary prior over phases is a different problem.

For a uniform **open** interval of length $L$, the Neumann spectrum $(\pi k/L)^2$, $k\ge0$, gives the same upper bound by the same quadratic form on $H^1$. The circle serves as a lower bound. Comparison of the sums with Gaussian integrals yields the exact asymptotic $\chi_{\max}=\log L+\frac12\log(e/(2\pi))+o(1)$ as $L\to\infty$ for this prior with speed at most one. Indeed both partition functions are $L/\sqrt{4\pi t}+O(1)$ at fixed $t$, so use $t=1/2$ upstairs. For the lower bound, the derivative sums at fixed $t$ give mean energy tending to $1/(2t)$, so the optimizing circle temperature tends to $1/2$ by monotonicity.

## 4. High sensitivity with nonuniform priors

On a general closed connected $M$ let the prior have strictly positive smooth density $p$ with respect to **unnormalized** Riemannian volume $dx$. Put $h_g(p)=-\int p\log p\,dx$. Let $C_p(E)$ maximize $\chi$ with $\frac14\int p\,\mathrm{tr}_g F\,dx\le E$ over Lipschitz families. Then

$$
\boxed{C_p(E)=h_g(p)+\frac d2\log\frac{eE}{2\pi d}+o(1),\qquad E\to\infty.}
$$

The same result holds with a pointwise trace budget. It holds as well under the stronger pointwise budget $F/4\preceq(E/d)g$.

For the upper bound apply Theorem 2 and weight the signal by $\sqrt p$ as in Theorem 3. Use the reference $\tau_t=e^{-t\Delta}/Z(t)$ on $L^2(dx)$. Its position density is $k_t(x,x)/Z(t)$ where $k_t$ is the heat kernel. As before,

$$
\chi\le t(E+\|\nabla\sqrt p\|_2^2)+\int p(x)\log k_t(x,x)\,dx+h_g(p).
$$

Take $t=d/(2E)$ and use $k_t(x,x)=(4\pi t)^{-d/2}(1+O(t))$ uniformly. For the lower bound use the heat vectors in Theorem 4 normalized separately at $x$ by $\sqrt{k_t(x,x)}$, now with eigenfunctions in $L^2(dx)$. The local pullback metric is $g/(2t)+O(1)$ uniformly, by the differentiated heat kernel expansion [2]. In detail the mixed $x,y$ derivative of the distance Gaussian on the diagonal contributes $g/(2t)$ and the derivative of the smooth leading coefficient contributes $O(1)$ after normalization. Use $t=(d/2E)(1+E^{-1/2})$ to meet even the stronger constraint for large $E$.

With input density $q_t=k_t(x,x)/Z(t)$ this signal has average $\tau_t$ in the spectral basis. With input $p$, call the average $\sigma$. Data processing gives $D(\sigma\Vert\tau_t)\le D(p\Vert q_t)$. Moreover $\mathrm{Tr}\,\sigma\Delta=\int p(x)(-\partial_t\log k_t(x,x))dx=d/(2t)+O(1)$ in that basis, by the differentiated diagonal expansion. Thus
$S(\sigma)\ge d/2+O(t)+h_g(p)+\int p\log k_t(x,x)\,dx$, obtaining the lower bound. No appeal to a limiting continuum of orthogonal signals is needed.

## Sources and boundaries

1. Courtade & Lee, [Information-theoretic Perspectives on the Bayesian Cramér–Rao Bound](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeLee_Barron2025.pdf), Corollary 1. This is prior art for the classical side.
2. Bérard, Besson & Gallot, [Embedding Riemannian manifolds by their heat kernel](https://www.insmi.cnrs.fr/sites/institut_insmi/files/download-file/BBG-Gafa.pdf), and Wang & Zhu, [Isometric embeddings via heat kernel](https://arxiv.org/abs/1305.5613). These classical embedding and heat kernel estimates are inputs.
3. Lu et al., [Number of bits returned by a quantum estimation](https://arxiv.org/abs/2403.17345), for earlier Fourier and Fisher estimates. Hall, [Entropic Heisenberg limits and uncertainty relations from the Holevo information bound](https://arxiv.org/abs/1804.01343), for unitary group orbits.
4. Becker, Datta, Lami & Rouzé, [Convergence rates for the quantum central limit theorem](https://doi.org/10.1007/s00220-021-03988-1), Eqs. 27–29, for the oscillator maximum entropy formula.

[Gaussian.lean](Gaussian.lean) checks the oscillator budget arithmetic, thermal cross-entropy comparison, summation given the relative entropy comparison, and monotonicity of the scalar advantage. These proofs use standard functional analysis, quantum relative entropy and heat kernel estimates. The operator and continuum arguments have not been formalized end to end. Publication priority is unverified.
