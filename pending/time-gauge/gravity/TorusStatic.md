# The Hessian and the spacetime at nonzero constant shape

Import `TorusStaticEinstein` and open `ADM.Quantum.Osgood.Static`. Take a chart `u : TorusAtlas.Atlas s c`, either branch \(c\ne0\), a window `Window u a` and constant traceless data \(e\) in the five shear coordinates, with \(\|e\|_\infty\le a\). The wave and free momentum coordinates vanish. The clock variable is log scale \(r=s+t\). Write
\[
  d_r=(r,(e,0),0),\qquad q=\delta+\operatorname{uniform}(e).
\]
The physical metric is \(e^{2r}q\). Throughout, “static” describes the normalized shape. The physical volume changes.

## Existence and stationarity

`momentum_zero` uses the local projected-constraint uniqueness theorem to show that the actual shifted momentum \(P(d_r)\) is zero. `vacuum` and `energy_zero` give exact vacuum data and \(u.H(d_r)=0\). Vanishing on this line alone would say nothing about a transverse derivative. `stationary` proves \(Du.H(d_r)=0\) in the whole atlas using the second-order factorization below. `solution` therefore gives an explicit solution of every reduced Hamilton equation on \((-a,a)\). `einstein` applies the [spacetime theorem](TorusNoether.md) to that curve for any normalized atlas gauge. All spacetime components obey \(\mathrm{Ric}=(3c^2/16)g\). This is a spatially flat expanding or contracting compact quotient. It has no spatially varying background curvature.

## Differentiating the constrained fields

For an arbitrary pair of strong chart directions \(x,p\), write \(X=\mathrm{frame}(x)\), \(P_0=e^{-2r}\mathrm{frame}(p)\), and
\[
 B_r(x,p)=\left.\partial_\tau P(d_r+\tau(0,x,p))\right|_{\tau=0}.
\]
The exact linearized identities are
\[
 \operatorname{div}_\delta B_r=0,\qquad
 B_r-P_0\ \perp\ \mathrm{TT}_\delta,\qquad
 q:B_r=-\frac{2}{c}e^{-r}\,\delta(\sqrt{\det q}\,R)[X].
\]
Here orthogonality uses the normalized coordinate mean, including constant TT tensors. `transverse` differentiates the vector equation, `correction` differentiates the TT pairing and `trace` differentiates the scalar equation. The [local Ricci derivative](TorusStaticRic.md) has mean zero but need not vanish pointwise. `control` bounds the squared norm of the divergence-free complementary difference by four times the squared norm of its \(q\)-trace. Thus these identities determine \(B_r\) uniquely.

For \(w=1/\sqrt{\det q}\) the actual Fréchet Hessian is
\[
 A_r(x,p)=2e^r\left[
  w\left\langle B_r:(q B_r q)-\tfrac12(q:B_r)^2\right\rangle-C_q(X)\right].
\]
The Hamiltonian here is `u.H`. The Schrödinger generator uses the additional factor \(-4/c\). `rescaled` derives the reduced energy from the scalar constraint. `taylor` factors out \(\tau^2\) exactly along the affine metric path using the regular divided momentum \(P/\tau\) and [the curvature coefficient](TorusStaticCurv.md). `radial` and `hessian` identify the continuous coefficient at zero with half the second Fréchet derivative.

## Scaling and uniform estimates

The TT part scales as \(e^{-2r}\), the curvature source as \(e^{-r}\). With \(b=e^{s-r}\), uniqueness gives
\[
 B_r(x,p)=bB_s(x,bp),\qquad
 A_r(x,p)=b A_s(x,bp)+(e^{r-s}-b)V(x),\qquad V(x)=-2e^s C_q(X).
\]
The rescaling of the momentum argument is essential. Merely multiplying the entire Hessian by one exponential would mix different powers of the scale. See `rescale_response` and `law`.

Assume also \(\|e\|_\infty\le1/768000\). This convenient sufficient bound is unoptimized. `uniform_bounds` proves that **one** \(L\ge1\) works simultaneously for all such shapes and \(|r-s|\le a\),
\[
 \|\nabla X\|_2^2\le L A_r(x,p),\qquad
 A_r(x,0)\le L(\|X\|_2^2+\|D^2 X\|_2^2),\qquad
 L^{-1}\|\mathrm{frame}(p)\|_2^2\le A_r(0,p)\le L\|\mathrm{frame}(p)\|_2^2 .
\]
[Parseval](TorusStaticMass.md) identifies the norms with `modalMass`, `modalSlope` and `modalCurve`. The [kinetic inequality](TorusStaticKin.md) needs only the zero mean trace for nonnegativity. Its nontrivial kernel prevents claiming coercivity on every divergence-free tensor with zero mean trace. For \(x=0\) the trace vanishes pointwise and a stronger estimate applies. For general \(x,p\), the curvature coefficient controls the first derivative, and for \(p=0\) the trace bound costs up to two spatial derivatives of \(X\). `geometry` supplies `StaticScaling` and `StaticBounds` together.

The result is local in data and scale. These are estimates on perturbations of a true vacuum solution in the full infinite chart. They do not by themselves construct a nonlinear evolution of the perturbations, select a continuation outside the chart, or establish a quantum clock signal.
