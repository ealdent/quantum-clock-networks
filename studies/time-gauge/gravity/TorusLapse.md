# The metric lapse and shift on the infinite TT slice

Import `TorusLapse`, namespace `ADM.Quantum.TorusLapse`. The result fixes the metric velocity at unit log-scale speed. It works with infinitely many spatial Fourier modes and an arbitrary normed real parameter space. Here TT means symmetric, flat-trace-free and flat-divergence-free, as in `LatticeAtlas.Free`.

## What the gauge fixes

Write the metric and its unit-lapse normal rate divided by the squared scale as \(\delta+h\) and \(-c(\delta+h)/2+B\), with \(c\ne0\). The theorem `gauge` finds a lapse \(N\) and zero-mean shift \(X\) such that

\[
 N\big[-\tfrac c2(\delta+h)+B\big]
     +\mathcal L_X(\delta+h)-2(\delta+h)\quad\text{is TT}.
\]

The input \(h\) is TT and \(B\) is symmetric. Define \(Y=-4B/c\), \(Z=h-2B/c\). Each entry of \(h,\partial h,Y,Z\) must have joint Fourier cost at most \(0<\epsilon\le 10^{-3}\). Cost bounds the sum of absolute Fourier coefficients weighted by the exponential of the spatial one-norm plus the norm of the parameter frequency. The same bounds apply to every parameter and spatial point. There is no finite cutoff in this assertion.

Set \(N=(-4/c)(1+f/2)\). The theorem gives \(cN<0\) everywhere and costs at most \(96\epsilon\) for \(f,X,\partial X\). Thus the lapse stays near \(-4/c\), and its sign follows the chosen branch. `Bounded.analytic` gives joint real analyticity of the lapse, shift and spatial shift derivatives. The normalized gauge is unique among all smooth torus fields and translates exactly when the data translate.

## Construction and bounds

The equivalent equation asks for
\[
 f\delta+\mathcal L_X\delta+Y+ f Z+\mathcal L_X h
\]
to have zero trace and divergence. On a spatial frequency \(p\), the flat correction with sine coefficient \(a\) in \(f\) and cosine coefficient \(-u\) in \(X\) has matrix \(P=a\delta+p\otimes u+u\otimes p\). The trace and radial system is invertible at every nonzero \(p\). At zero frequency we set \(u=0\) and take one third of the scalar datum. Centering removes the vector zero mode.

* `scalar_record` and `vector_record` control \(a,u,\partial X\) by the identity \(P:P=2|p|^2|u|^2+2(p\cdot u+a)^2+a^2\). The scalar bound is one times the datum. Each vector entry costs at most five times the datum divided by \(1+|p|_1\), recovering the derivative lost to divergence.
* `inverse` combines these into a bound of 16 for the flat inverse. `sum_budget` and `Values.project` pass derivatives, zero mean, trace and divergence through arbitrary absolutely budgeted sums. The perturbation costs at most \(10\epsilon\) times the generator budget. Trace and divergence cost a further factor three. The resulting iteration contracts by at most \(480\epsilon\), below one half.
* `solve_bound` allows a separate source cost \(b>0\) and bounds the solution by \(96b\). The existence part only needs symmetry of \(h\). In `physical_modulo`, one may subtract any TT predictor \(T\) from \(Y\) when budgeting the source. If the remainder costs \(b\le 10^{-3}\), the lapse correction and shift cost at most \(96b\) and the resulting TT velocity differs from \(T\) by at most \(290b\) in entrywise cost.

## Smooth uniqueness and the separate stability estimate

Assume \(h\) is TT. Put \(J_{ij}=\partial_i X_j\), \(F=f\delta+J+J^T\), \(D=fZ+\mathcal L_X h\). The flat strain identity gives \(\|F\|_2^2\ge E=\|f\|_2^2+\|J\|_2^2\) in the normalized torus mean. The crucial cancellation is

\[
 \langle F,X\cdot\nabla h\rangle
    =2\langle h,J^2-(\operatorname{div}X)J\rangle .
\]

Indeed \(X\cdot\nabla J=\nabla(X\cdot\nabla X)-J^2\). The gradient drops out against divergence-free \(h\) after integration by parts. No bound on the undifferentiated shift is needed.

If the entries of \(h,Z\) are bounded pointwise by \(n\ge0\), `pairing_bound` gives \(|\langle F,D\rangle|\le297nE\). For \(297n\le1\), `operator_estimate` gives, for **every smooth TT** \(T\),

\[
 (1-297n)^2 E\le\|F+D-T\|_2^2 .
\]

Only pointwise bounds on the coefficients enter this estimate. `stability` applies it to two forcings. When \(297n<1\), `physical_unique` proves two physical gauges for the same input agree exactly in lapse and differ in shift by a spatial constant. Every such constant is allowed. This also proves translation covariance after setting the shift mean to zero. The constants are sufficient bounds without an optimality claim.

The construction concerns the metric half of the instantaneous ADM equations. It requires the specified normalized normal rate, and leaves the momentum equation, full time-dependent existence, general spatial diffeomorphisms and quantization open.

## Lean verification

Build suffixes of `TorusLapse` in order `Cost`, `Sum`, `Record`, `Wave`, `Inverse`, `Equation`, `Physical`, `Cancellation`, `Point`, `Estimate`, `Kernel`, `Unique`, `Gauge`, `Bounds`, then the unsuffixed module. All passed Lean 4.24.0 with `-j2 --trust=0 -DwarningAsError=true`. Axiom checks on the main results list only `propext`, `Classical.choice` and `Quot.sound`.
