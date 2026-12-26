# Which continuum could these clocks describe?

[Study 26](README.md) · [Exact grouping](Decimation.md) · [Recovering the interval without a position coordinate](Detuning.md)

There are two routes into this result. Start with the energy inequality below and ask which probability distribution can attain the largest gap. Or start with two detectors of a static operator and reconstruct the interval from their response. This chapter takes the first route. The two arrive at the same distribution, including both boundary atoms.

## 1. State the physical input

Give the two endpoint readings weights $a,b>0$. Allow **any** positive interior measure $\nu$ with mass $1-a-b$. No density is postulated. Let $\mu=a\delta_0+\nu+b\delta_1$. Suppose that for every real $C^1$ test $g$,
$$
\sigma^2\operatorname{Var}_\mu(g)\ \le\ \int |g'|^2\,d\nu,\qquad \sigma>0. \tag{1}
$$

This condition is substantive. For a normalized, simple zero-energy state $w$, suppose a dimensionless position observable $X$ has law $\mu$. If $H\ge0$ has gap $\gamma$ and
$\langle g(X)w,Hg(X)w\rangle\le L^{-2}\int |g'|^2d\nu$
as quadratic forms, the variational gap gives (1) with $\sigma=L\sqrt{\gamma}$. One might know the energy estimate from a local generator, or impose (1) as a test. Degenerate ground spaces require subtracting the **whole** ground projection. Applying the scalar assertion separately to arbitrary vectors without checking this would be wrong. See [the local operator argument](LocalClock.md).

Write $K=\cosh\sigma$, $S=\sinh\sigma$. Then

$$
\boxed{\quad b\le b_*=\frac{1-a}{1+a S^2}\quad}
$$

and equality is possible for every $0<a<1$. **At equality (1) holds for exactly one interior measure.** Put
$$
r_*=-\frac{(1-a)S}{K},\qquad R(x)=\cosh(\sigma x)+r_*\sinh(\sigma x),\qquad
c=\frac{a(1-a)\sigma S}{K}.
$$
It is $d\nu=\rho(x)\,dx$ with $\rho=c/R^2$. Here $R$ and $c$ are $D/K$ and $c_{\rm grid}/K^2$ in the notation of [Decimation](Decimation.md). The right side of (1) admits no larger rate for this measure. This proves a sharp characterization in this specific class. The upper bound itself agrees with [Friedman and Tillich, Theorem 1.1](https://www.cs.ubc.ca/~jf/pubs/web_stuff/distance.pdf).

**Lean statement.** [OneInterval](formal/OneInterval.lean) proves `optimum`, `one_interval` and `match_finite`. These cover a positive interior functional on continuous functions and tests given by differentiable extensions with continuous derivative on $\mathbb R$. This includes finite Borel measures on the unit interval. Every continuous observable there has a continuous extension. A $C^1$ function can be continued by tangent lines. The conclusion at equality is equality on **all continuous observables**.

## 2. Proof that the law is forced

Center a hyperbolic sine by putting
$$
r=-\frac{\int\sinh(\sigma x)\,d\mu}{\int\cosh(\sigma x)\,d\mu},\quad
f=\sinh(\sigma x)+r\cosh(\sigma x),\quad R_r=\cosh(\sigma x)+r\sinh(\sigma x).
$$
The denominator is positive, $-1\le r\le0$, and $\int f\,d\mu=0$. Use $f'=\sigma R_r$ and $R_r^2-f^2=1-r^2$. The excess of the right side of (1) over the left on $f$ is $\sigma^2 e$, where
$$
e=1-a-r^2-b(K+rS)^2\ge0.
$$
The entire shortfall splits into two squares or nonnegative terms,
$$
\Delta=(1-a)(1-b)-abK^2
=(1+bS^2)e+\big((1+bS^2)r+bKS\big)^2. \tag{2}
$$
This proves the bound. At equality $e=0$ and $r=r_*$. Let $Q$ be the quadratic form given by the right side of (1) minus the left, with $Q(f,g)$ its bilinear version. Positivity gives $|Q(f,g)|^2\le Q(f)Q(g)$. Therefore $Q(f,g)=0$ at equality. Take $g=R h$ with $h$ arbitrary. The terms containing $fh$ in the interior cancel, because $R'=\sigma f$. The two boundary terms give
$$
\int R^2 h'\,d\nu=c\,\big(h(1)-h(0)\big).
$$
For any continuous test $k$, take $h$ to be a primitive of $k/R^2$. The function $R$ is strictly positive, since
$R=a\cosh(\sigma x)+(1-a)\cosh(\sigma(1-x))/K$.
Thus $\int k\,d\nu=\int_0^1 k c/R^2\,dx$. In particular singular components cannot remain at equality.

[LineEnergy](formal/LineEnergy.lean) verifies the cross inequality. [Hyperbolic](formal/Hyperbolic.lean) and [IntervalPrice](formal/IntervalPrice.lean) verify the test and (2). [WeakLaw](formal/WeakLaw.lean) and [ForcedDensity](formal/ForcedDensity.lean) carry out the cancellation and the primitive argument.

**Stability.** Even without equality, for every continuous $|k|\le1$ on $[0,1]$ one has
$$
\left|\int R_r^2 k\,d\nu
-\sigma b f(1)R_r(1)\int_0^1 k\,dx\right|
\le (1+\sigma)K\sqrt{\Delta}. \tag{3}
$$
This bounds the total variation of the **weighted** discrepancy, using the convention of supremum over tests bounded by one. Use $h(x)=\int_0^x k$, $g=R_r h$ in the same cross inequality. We have $|g'|\le(1+\sigma)K$ and $Q(g)\le\int |g'|^2\,d\nu$. Equation (2) gives $e\le\Delta$. No derivative of $k$ appears. For near-optimal measures, $r$ in (3) is the actual centered coefficient. Its error relative to the zero of the second term in (2) is at most $\sqrt{\Delta}/(1+bS^2)$. [IntegralControl](formal/IntegralControl.lean) and [Variation](formal/Variation.lean) prove the continuous-test estimate.

## 3. Existence by an energy identity

The interior mass has cumulative weight, including the left atom,
$$
F(x)=a\frac{\cosh(\sigma x)}{R(x)}.
$$
It has derivative $\rho$, starts at $a$ and ends at $1-b$ before the right atom. To establish (1), take a real $g$ with zero mean under this law and define
$$
J(x)=a g(0)+\int_0^x\rho(t)g(t)\,dt.
$$
Then $J(1)=-b g(1)$. The exact identity is
$$
\int_0^1\rho(g')^2\,dx-\sigma^2\int g^2\,d\mu
=\int_0^1\rho\left(g'+\frac{\sigma^2 J}{\rho}\right)^2dx+
\frac{\sigma^2}{c}\int_0^1\big((JR)'\big)^2dx. \tag{4}
$$
To check it, expand the integrands using $R''=\sigma^2R$, $J'=\rho g$. The right side minus the interior left side has integrand
$\sigma^2(2Jg+J^2 RR'/c)'$.
The identities $aR(0)R'(0)=-c$, $bR(1)R'(1)=c$ supply the two boundary contributions with the required signs. Subtract the mean to get the general case. Testing with the centered $f$ attains the gap.

[InnerMass](formal/InnerMass.lean), [CanonicalLaw](formal/CanonicalLaw.lean), [TwoSquares](formal/TwoSquares.lean) and [ContinuousGap](formal/ContinuousGap.lean) construct the functional, prove the local identity, integrate it including the atoms and verify the equivalence.

## 4. One operator for all finite resolutions

Here is a written construction of the full spectral law. Work on $L^2(\mu)$ with the form $\int_0^1 \rho |g'|^2dx$. The domain consists of $H^1$ functions with atomic values equal to their traces. It is dense because one can adjust a boundary value on a short interval at arbitrarily small $L^2(\mu)$ cost. The form is closed by the trace theorem and the positive lower and upper bounds on $\rho$. Define $A g=\sqrt{\rho}\,g'$ into $L^2(dx)$. Its kernel is the constants. It is onto by taking primitives. Integration by parts gives
$$
A^\dagger v=\frac{R'v-Rv'}{\sqrt c}\ \text{in the interior},\qquad
(A^\dagger v)(0)=-\sqrt{\rho(0)}v(0)/a,\quad
(A^\dagger v)(1)=\sqrt{\rho(1)}v(1)/b.
$$
The adjoint domain is $H^1$ in the second space, as follows by first testing compactly supported functions. For its output to belong to the domain of $A$, the interior formula must match both boundary values. This gives $v'(0)=v'(1)=0$. Consequently $AA^\dagger=-\partial_x^2+\sigma^2$ with Neumann conditions. The spectrum of $H=A^\dagger A$ consists of a single zero and
$$
\lambda_j=\sigma^2+j^2\pi^2,\qquad
g_j=A^\dagger\phi_j/\sqrt{\lambda_j},\qquad
\phi_j=\sqrt{2-\mathbf1_{j=0}}\cos(j\pi x),\quad j\ge0 .
$$
Completeness follows from the Neumann cosine basis and the polar decomposition of $A$.

Write $V_x$ for the indicator of the prefix through $x$ including the first atom and excluding the last, even at $x=1$. Integrating the displayed adjoint gives
$$
\langle V_x,g_j\rangle_\mu=-\sqrt{\rho(x)}\,\phi_j(x)/\sqrt{\lambda_j}.
$$
Put $C(h)=\cos(h\sqrt{H-\sigma^2})$, taking $\cosh(\sigma h)$ on the ground. At grid spacing $h=1/m$, for $x$ an interior grid cut,
$$
C(h)V_x=\frac{R(x-h)V_{x-h}+R(x+h)V_{x+h}}{2R(x)}.
$$
This holds on excited coefficients by cosine addition. It holds on the ground since $RF=a\cosh(\sigma x)$. At $x=0$ the expression is $R(h)V_h/R(0)$. For the right atom it is $R(1-h)(1-V_{1-h})/R(1)$. Thus the space of bin-constant functions with both atoms separate is invariant. This is exactly the folded finite operator, including the endpoints. Different grids refer to one stationary law. [Numerical checks](checks/decimation.py) test the recurrence, the boundary conditions and the mode identities.

Here $h$ is an argument of a real spectral function. There is no assumption of an observed sequence of visits to these positions. The next question is whether a position observable is needed even to **specify** the evidence.
