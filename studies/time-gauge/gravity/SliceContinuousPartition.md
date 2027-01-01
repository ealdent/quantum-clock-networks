# Continuous spectral localization

Import `SliceContinuousPartition` and open `ADM.Slice.Partition`.
The only external project import is `SliceBranchSharpBase`.

Let \(A\) be bounded self-adjoint on a complex Hilbert space and let
\(K\) be a bounded complex-linear map into any complex normed space.
If for all \(t\in\sigma_{\mathbb R}(A)\) and all \(x\),
\[
 \|Kx\|\le C\|(A-t)x\|+\varepsilon\|x\|,
\]
with \(C,\varepsilon\ge0\) and \(\sigma_{\mathbb R}(A)\subset[a,b]\),
`stable` proves
\[
 \|K\|^2\le\left(\tfrac92 C(b-a)+\varepsilon\right)\varepsilon.
\]
At zero error `spectral` and `vanish` give \(K=0\) for spectral and
interval tests respectively. No eigenbasis or finite spectrum is assumed.

For a positive self-adjoint effect \(K\), `form_stable` instead assumes
\(\operatorname{Re}\langle x,Kx\rangle\le C\|(A-t)x\|^2+\varepsilon\|x\|^2\).
Using the square root gives
\[
 \|K\|\le\left(\tfrac92\sqrt C(b-a)+\sqrt\varepsilon\right)\sqrt\varepsilon.
\]
`form` gives the requested looser constant 5 for tests on the interval.
`form_spectral` and `form_vanish` are the two exact versions.

## Proof checked in Lean

A continuous function of \(A\) supported spectrally in an interval of width
\(d\) produces vectors with residual at most \(d\) times their norm at any
spectral point of that interval. Split the multiplier by a continuous ramp
across two intervals of width \(qd\) with \(q>1/2\). The two vectors sum
exactly. Their difference results from a contraction on the parent vector,
so the parallelogram law bounds the sum of their squared norms.

After \(n\) splits the estimate holds for all such \(q\). Taking \(q\) down
to \(1/2\) in the numerical bound gives `dyadic`
\[
 \|K\|^2\le m\left(C(b-a)/m+\varepsilon\right)^2,\qquad m=2^n .
\]
Choose \(m\le C(b-a)/\varepsilon<2m\) when possible, otherwise \(m=1\).
The proof treats zero error separately.

## Sharpness of the form exponent, analytic example only

On \(L^2[0,1]\) take \(A\) to multiply by the coordinate and \(K\) to be
\(r/4\) times the orthogonal projection onto constants, \(0<r<1\).
Cauchy–Schwarz and
\(\int_0^1 ((s-t)^2+r^2)^{-1}\,ds\le4/r\)
give the form hypothesis with \(C=1,\ \varepsilon=r^2\). The integral bound
follows by splitting at distance \(r\) from \(t\) and integrating \(u^{-2}\)
on each tail. Thus \(\|K\|=\sqrt{\varepsilon}/4\). A better exponent would
require extra assumptions. This last example is separate from the Lean
proofs and makes no claim of realization by a specific gravity model.
