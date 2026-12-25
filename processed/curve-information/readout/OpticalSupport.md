# A singular capacity-achieving prior for real coherent states

This note extends the infinite-support argument in [Optics.md](../Optics.md). It uses the same optical model at **every** fixed peak mean photon number $t>0$. No small-energy approximation enters.

**Theorem.** Let $I=[-\sqrt t,\sqrt t]$. The unique maximizing probability measure $\mu$ for the Holevo information of the real coherent-state alphabet on $I$ is carried by a Borel set of logarithmic capacity zero. In particular, it is singular with respect to Lebesgue measure, with a full-measure set of Hausdorff dimension zero, and it has infinite support.

A full-measure set can have a much larger closure. The theorem does not imply that the closed topological support has capacity zero or that the prior is purely atomic. Here logarithmic capacity is the potential-theoretic notion on the complex plane, distinct from communication capacity.

## 1. The optimality condition

Let $\psi(x)=e^{-x^2/2}\sum_{n\ge0}x^n |n\rangle/\sqrt{n!}$,
$\rho=\int P_{\psi(x)}\,d\mu(x)$, and $C=S(\rho)$. The compactness, continuity, uniqueness and infinite-support arguments are in [Optics.md](../Optics.md), Section 7 of the proof. There is no null space of $\rho$. A null vector would have zero overlap with $\psi(x)$ almost surely, making its entire power series vanish on an infinite bounded set, hence identically.

Define $D(x)=D(P_{\psi(x)}\Vert\rho)$ for all real $x$, allowing infinity. Then
$$
D(x)\le C\quad(x\in I),\qquad D(x)=C\quad(\mu\text{-almost surely}).
$$
Indeed for $\rho_s=(1-s)\rho+sP_{\psi(x)}$, $0<s<1$, optimality implies
$$
(1-s)D(\rho\Vert\rho_s)+sD(P_{\psi(x)}\Vert\rho_s)
=S(\rho_s)-(1-s)S(\rho)\le sC.
$$
Nonnegativity and lower semicontinuity give the inequality as $s\downarrow0$. Integration in an eigenbasis of $\rho$ gives $\int D(x)d\mu(x)=C$ by Tonelli's theorem.

Choose a real orthonormal eigenbasis $v_j$ of $\rho$ in photon coordinates, with eigenvalues $\lambda_j>0$ in decreasing order starting at $j=1$. Such a basis exists since the density matrix is real symmetric. Write
$$
f_j(z)=\sum_{n\ge0}(v_j)_n z^n/\sqrt{n!}.
$$
These entire functions satisfy
$$
|f_j(z)|\le e^{|z|^2/2},\quad
\int_I |f_j(x)|^2d\mu(x)\le e^t\lambda_j,\quad
\sum_{j>n}\lambda_j\le e^t t^n/n!.
$$
The last estimate follows by retaining the first $n$ photon levels, using the Poisson tail bound, and the optimality of the first $n$ eigendirections. For real $x$,
$$
D(x)=e^{-x^2}\sum_j(-\log\lambda_j)f_j(x)^2. \tag{1}
$$

## 2. A nonpolar part would force analyticity

Fix $B>\max(1,2\sqrt t)$. For a measure $\sigma$ on $I$ put
$$
U_\sigma(x)=\int_I \log(B/|x-y|)\,d\sigma(y).
$$
It is nonnegative on $I$. Suppose a nonzero submeasure $0<\nu\le\mu$ obeys $U_\nu(x)\le M$ throughout $I$. We show (1) extends to an entire function. This uses a direct maximum-principle argument, so no regularity of the support of $\nu$ is required.

Fix $R>\sqrt t$ as large as desired and choose $H>R$. For all large $j$, the compact set
$$
E_j=\{x\in I: |f_j(x)|\le\lambda_j^{1/4}\}
$$
has $\nu$-mass at least $\nu(I)/2$ by the second estimate above. In the disk $|z|<H$ use the Green potential
$$
V_j(z)=\int_{E_j}\log\left|\frac{H^2-zy}{H(z-y)}\right|\,d\nu(y).
$$
It is nonnegative, harmonic off $E_j$, zero on the outer circle, and has a uniform positive lower bound $m_R$ on $|z|\le R$. Indeed the integrand is uniformly positive there, by
$|H^2-zy|^2-H^2|z-y|^2=(H^2-|z|^2)(H^2-y^2)$ and compactness. It also has a uniform upper bound $M_H>0$ throughout the disk. For the singular term in the integral use the nearest point $x\in I$ to $z$, so $|z-y|\ge|x-y|$ for real $y\in I$, and bound by $U_\nu(x)$. The numerator is bounded by $H(H+\sqrt t)$.

Let $A=e^{H^2/2}$ and $b_j=\log(A/\lambda_j^{1/4})$. The subharmonic function
$$
\log(|f_j(z)|/A)+(b_j/M_H)V_j(z)
$$
has upper boundary limits at most zero on the disk minus $E_j$, including all approaches to $E_j$ since $V_j\le M_H$. The maximum principle gives
$$
\sup_{|z|\le R}|f_j(z)|\le A\lambda_j^{m_R/(4M_H)}.
$$
This also holds directly on $E_j$ since $m_R\le M_H$. The factorial eigenvalue tail therefore gives local uniform convergence of (1) with $z$ substituted for $x$. Its entire extension equals $C$ on an infinite bounded set and must be constant.

That is impossible. On the real line Jensen's inequality for $-\log$ gives
$$
D(x)\ge-\log\langle\psi(x),\rho\psi(x)\rangle
=-\log\int_I e^{-(x-y)^2}d\mu(y)
\ge\operatorname{dist}(x,I)^2.
$$
Thus no such nonzero submeasure exists.

## 3. Why the carrier is polar

It follows that $U_\mu=\infty$ almost surely for $\mu$. Otherwise restrict $\mu$ to a positive-mass compact subset $K$ of some level set $\{U_\mu\le M\}\cap I$. Its restricted potential is bounded on $K$ by nonnegativity of the kernel on $I\times I$. For $x\in I$ let $x_0$ be a nearest point of $K$. For $y\in K$, $|x_0-y|\le2|x-y|$. This extends the bound to all $I$ at a cost of at most $\log 2$, contrary to Section 2.

The Borel set $E=\{x\in I:U_\mu(x)=\infty\}$ has logarithmic capacity zero. Indeed if a probability $\tau$ carried by $E$ had finite logarithmic energy $\int U_\tau\,d\tau$, the same compact restriction argument would give a nonzero submeasure $\sigma$ carried by $E$ with bounded potential on $I$. Then Tonelli would give
$$
\infty=\int U_\mu\,d\sigma=\int U_\sigma\,d\mu<\infty.
$$
This proves zero capacity by the energy characterization, and rules out positive Lebesgue measure since normalized length on any positive-length subset has finite logarithmic energy.

For clarity one can deduce zero Hausdorff dimension directly. By integrating the kernel in layers, $U_\mu(x)=\int_0^B\mu((x-r,x+r))\,dr/r$. For each $s>0$ and $x\in E$, arbitrarily small radii have $\mu((x-r,x+r))\ge r^{s/2}$. Keep radii below $\delta$ and take a disjoint subfamily whose fivefold expansions cover $E$ by the elementary covering lemma. The sum of the $s$-powers of the expanded diameters is at most $10^s\delta^{s/2}\mu(I)$. Let $\delta$ tend to zero.

## Scope

The proof is analytic and has no Lean coverage. Its key assumptions include exact pure coherent outputs, a bounded real interval of allowed amplitudes, and unrestricted collective decoding for the communication interpretation. The use of one real quadrature matters since an entire function of one complex variable is fixed by its values on any infinite compact real set with an accumulation point. No analogous assertion for the full complex disk follows from this argument.

## General analytic signal families

The carrier theorem is more general. Let $J$ be a connected open real interval, and let $\psi:J\to\mathcal H$ be a norm-real-analytic curve of unit vectors in a separable complex Hilbert space. Suppose some sequence $x_k\in J$ escapes weakly, in the sense that $\psi(x_k)\rightharpoonup0$. For any infinite compact allowed alphabet $I\subset J$ the maximum entropy of the average pure state is attained. **Every maximizing prior has infinite support and is carried by a set of logarithmic capacity zero.** Uniqueness requires a separate argument. No injectivity of the parametrization is needed.

Here are the changes to the proof.

* **Finite-dimensional approximations.** Cover $I$ by finitely many intervals within which the vector Taylor expansions converge on a complex disk at least twice the radius of the interval. Taking the first $n$ coefficients at each of the $m$ centers gives a common subspace of dimension at most $mn$ with projection error $O(2^{-n})$ uniformly on $I$. Consequently the eigenvalue tail beyond $mn$ is $O(4^{-n})$ uniformly over priors. Trace-norm convergence of averages under weak convergence of priors follows by the same finite-rank approximation. Entropy is continuous on this set by continuity of each ordered eigenvalue and the uniform summability of its entropy contributions, using $-p\log p\le C\sqrt p$ on $[0,1]$. Compactness proves attainment.
* **Span.** Work on the closed span of the signals on $J$. The span of the signals on $I$ is dense in it by the identity theorem, and this space is infinite dimensional by weak escape. A finite-rank optimum is impossible by the relative entropy inequality in Section 1, as every allowed pure signal must lie in its support space. Thus the prior has infinite support. The same identity theorem applied to that support gives a trivial null space.
* **Analytic continuation.** Write $f_j(z)=\langle v_j,\psi(z)\rangle$ in local holomorphic extensions of the vector Taylor series, taking the inner product linear in its second argument. These functions are uniformly bounded on each smaller closed disk, and $\int |f_j|^2d\mu=\lambda_j$. If a nonzero submeasure with bounded potential exists, restrict it to a sufficiently short closed subinterval inside one such disk where it still has positive mass. The argument in Section 2 on a translated disk gives $|f_j|\le C\lambda_j^\alpha$ in a neighborhood of this subinterval, with $\alpha>0$. For arbitrary compact $I$ the nearest-point inequality of Section 3 gives the upper potential bound also at points between components.
* **Propagation.** The set of real points admitting such a local power bound is open and closed in $J$. For closedness, take a limit point $x$ with a common holomorphic extension bounded on the disk of radius $4r$ centered at $x$. Take a point $y$ already admitting the bound with $|x-y|<r/2$. The bound holds on some disk of radius $0<r'<r$ centered at $y$. Apply the three-circle theorem at radii $r',r,2r$ about $y$, using the common uniform bound on the largest circle. The resulting exponent is still positive on the middle disk, giving the required neighborhood of $x$. This proves the local power bound throughout $J$. The series $\sum_j(-\log\lambda_j)f_j(z)\overline{f_j(\bar z)}$ therefore defines a real-analytic extension of $D$ along $J$, by geometric eigenvalue decay. Its equality to $C$ on a set with a limit point forces equality on $J$. But $\langle\psi(x_k),\rho\psi(x_k)\rangle\to0$ by compactness of $\rho$ and weak escape. Jensen's bound gives a contradiction.

Section 3 now applies with $B$ larger than the diameter of $I$. For example this covers coherent signals on any nonconstant polynomial curve in a finite collection of complex-mode amplitudes indexed by a single real parameter. The Fock expansion is norm-real-analytic, the amplitude norm tends to infinity along the real line, and every fixed photon-basis coefficient tends to zero. Another example is a Gaussian wave packet translated along a line, whose complex translates give a locally norm-holomorphic family and whose large real translations converge weakly to zero. For real amplitudes without the weak-escape hypothesis, a closed periodic family could have a constant information cost and a continuous optimizing prior, so the escape condition has a substantive role.
