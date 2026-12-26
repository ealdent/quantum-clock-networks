# How much silence can a spectrum buy?

[Study 26](README.md) · [Exact calibrated response](Modular.md) · [Finite tests](WeakTests.md) · [Noise in calibration](ClockError.md)

Small *total* return signal and a finite list of weak returns are different promises. For the first there is an exact tradeoff. This appendix gives the extremizers for the logarithmic clock and for a clock with part of its spectrum missing. The proof uses scalar spectral measures, so hidden multiplicities cannot increase the upper bounds. For related constrained analytic approximation see [Baratchart, Leblond and Seyfert](https://arxiv.org/abs/0911.1441).

Let $\sigma$ be a finite complex measure on the circle. Define
$$
\alpha=\left|\int d\sigma\right|,\qquad
\epsilon^2=\sum_{j\ge1}\left|\int z^j\,d\sigma\right|^2,\qquad
\int\frac{|d\sigma|}{w}\le1.
$$
The last condition excludes mass where $w=0$. We take either the continuous modular weight of [Modular](Modular.md), or $w=1_K$ on a closed allowed spectrum $K$.

For the calibrated signal take $d\sigma=-i\bar z\tau(z)\langle b,dP_U(z)a\rangle$ on the complexified fluctuation space. Then $\alpha=|s_{-1}|$ and $\epsilon^2=\sum_{n\ge0}|s_n|^2$. The variation condition follows by Cauchy–Schwarz for spectral partitions and $\|a\|,\|b\|\le1$. For ordinary overlaps $\langle b,U^j a\rangle$ on a complex Hilbert space use $d\sigma=\langle b,dP_U a\rangle$ instead and $w=1_K$. These two cases have different physical meanings.

## The exact frontier

Fix $0<r<1$ and let $dm$ be normalized angular measure. Set
$$
v=\max(w,r),\quad t=\exp\int\log v\,dm,\quad s=t/r,\quad
D=t^2\int v^{-2}\,dm-1,\qquad C=\frac{t}{s^2-1-D}.
$$
Assume $w>r$ on a set of positive measure, so the denominator is positive. Then
$$
\boxed{\quad\alpha\le t+\epsilon\sqrt D,\qquad
\text{equality attained at }(\epsilon,\alpha)=(C\sqrt D,C(s^2-1)).\quad}
$$
Every point on this parametric curve is therefore optimal at its stated error budget.

Take the outer analytic $p$ with $p(0)=1$ and $|p|=t/v$. It and its reciprocal are bounded. For a Lipschitz boundary log modulus use the construction for $h$ in [Modular](Modular.md). The Fourier coefficients of the log are absolutely summable by square integrability of its derivative and Cauchy–Schwarz. Both exponential series belong to the algebra of absolutely convergent Fourier series. With $p(z)=1+\sum_{j\ge1}p_j z^j$, Parseval gives $\sum_{j\ge1}|p_j|^2=D$. The constant moment differs from $\int p\,d\sigma$ by at most $\epsilon\sqrt D$. Also $w|p|\le t$, giving the bound. For a closed $K$ use the Lipschitz majorants $v_n=\max(r,1-n\,{\rm dist}(z,K))$. The same argument bounds every measure, including singular ones supported on $K$. Pass to the limit in $t,D$ by dominated convergence.

To attain the bound take the absolutely continuous measure
$$
d\sigma=C\left(s^2/p-\overline p\right)dm.
$$
For a discontinuous modulus the analytic exponential of the Poisson extension plus harmonic conjugate still gives the bounded, boundedly invertible factor, using radial $L^2$ boundary values. Its quotient above vanishes wherever $w\le r$. On the remainder the variation density divided by $w$ is $C(s^2-|p|^2)/t$, which integrates to 1. Positive moments are $-C\overline{p_j}$ and the constant moment is $C(s^2-1)$.

To realize this by vectors, take $U$ to be multiplication by $z$ on the allowed support and both moduli equal to the square root of the variation density divided by $w$. Choose their relative phase so that the displayed cross measure results, including the multiplier $-i\bar z\tau$ for the modular test. With a conjugation-symmetric weight the outer factor has real Taylor coefficients and the phases can be chosen to preserve the real form. These optimized vectors need not be binary probes. In the ordinary overlap case a nonsymmetric $K$ works on complex space as well.

## Two consequences

**A missing spectral region.** Let $g=1-m(K)$ with $0<g<1$. Then $t=r^g$, $s=r^{g-1}$ and $D=(1-g)t^2+gs^2-1$. As $r$ runs from 0 to 1 the error continuously connects 0 to $\sqrt{g/(2(1-g))}$, while the allowed signal connects 0 to 1. The limiting measure at the top can be taken uniform on $K$ divided by $1-g$, by Parseval for its real density. Higher error budgets cannot improve on 1. In particular with a whole semicircle missing,
$$
\alpha^2\le 2\sqrt2\,\epsilon-2\epsilon^2
\qquad (0\le\epsilon\le1/\sqrt2),
$$
sharply. This follows from $\epsilon=\sqrt2 r/(1+r)$ and $\alpha=2\sqrt r/(1+r)$. A nonnegative ordinary energy generator under the Cayley map supplies just such a closed semicircle of allowed spectral values. It cannot carry the exact one-way overlaps. There is no conflict with the two-sided **modular** spectrum, or with a response using both signs of energy differences.

**The modular weight.** Write $\eta=\eta_\kappa$ and $c=4/(\pi\kappa)$. Near $z=-1$ the weight rises with angular slope $\kappa/4$, so $m\{w<h\}=ch+o(h)$. Integration in layers gives
$$
\log(t/\eta)=\int_0^r m\{w<h\}\frac{dh}h=cr+o(r),
\qquad \int v^{-2}\,dm=1+\int_r^1 2m\{w<h\}\frac{dh}{h^3}\sim2c/r .
$$
Thus $\epsilon\sim\sqrt{2c}\,r^{3/2}$ and $\alpha/\eta=1+3cr+o(r)$. The exact maximum at small budget is
$$
\frac{\alpha_{\max}(\epsilon)}{\eta}
=1+3(c^2/2)^{1/3}\epsilon^{2/3}+o(\epsilon^{2/3}).
$$
Continuity of the parameter formulas near zero gives each sufficiently small error. The exponent here concerns the response at a fixed calibrated rate. The [different exponent for noisy spectator calibration](SharpError.md) concerns recovering the rate function itself.

The scalar functional calculus and extremal measures in this appendix are written arguments. [Numerical checks](checks/outer.py) use direct Fourier sums as well as the closed formulas.
