# Uniform interpolation and the flat gauge on the three-torus

All theorems below are in `ADM.Quantum.TorusInterpolation`.
The mean is the project's normalized integral on the smooth \(2\pi\)-periodic
three-torus. Use \(\|u\|_2^2=\operatorname{avg}(u^2)\).

## Uniform interpolation

Import `TorusInterpolation` for `interpolate`. Let \(A_i\) be smooth real
fields indexed by an arbitrary type, with \(y_i\ge0\). Suppose every fixed
spatial derivative is uniformly bounded over points and indices, and
\(\|A_i\|_2^2\le C y_i^2\). For every derivative word \(J\),
\[
 |D_J A_i(x)|\le C_J\,y_i^{3/4}.
\]
The same statement holds with any fixed exponent \(0<\beta<1\), using
`interpolate_exponent` from `TorusInterpolationExponent`. The constants
can depend on the chosen order and exponent. Both results include zero scales.

The finite-order theorem `interpolate_dyadic` uses only orders through
\(2^n(|J|+3)\) for exponent \(1-2^{-n}\). Integration by parts reverses
the derivative word and Cauchy–Schwarz gives
\[
 \|D_J f\|_2^4\le\|f\|_2^2\,\|D_{J^{\rm rev}}D_J f\|_2^2 .
\]
Iterate this estimate and apply the existing pointwise bound
`TorusSpace.KernelTrace.point_bound`. By `point` in `TorusInterpolationPoint`
the latter step needs only eight specified higher derivative norms. If their
squares are at most \(B\) and the original squared norm is at most \(Bt^2\),
the explicit pointwise constant is \(\sqrt{8(1+2\pi)^3 B}\).

Import `TorusInterpolationSharp` for `endpoint_fails`. Even the uniform
norm of the field itself need not be bounded by a common constant times
its L² norm. The proof chooses positive multiples of \(\cos^n x_0\) to keep
each fixed derivative bounded. The ratios of norms are unaffected by these
multiples. Periodic integration by parts gives the recurrence
\((2n+2)W_{n+1}=(2n+1)W_n\) for \(W_n=\operatorname{avg}(\cos^{2n}x_0)\),
implying \((n+1)W_n^2\le1\). This rules out a Lipschitz conclusion based on
the stated bounds alone.

## Gauge and chart estimates

Import `TorusInterpolationFlat`. The scalar Parseval identity in
`TorusInterpolationFlatSeries` follows by tracing the existing transverse
tensor Poisson inverse against all nine matrix units. Its factor two is the
rank of the tensor projection at each nonzero frequency. The frequency
bound \(|k|\ge1\) yields the mean-subtracted Poincaré inequality with
constant one.

* `flat_strong` bounds \(\|f\|_2^2+\|X\|_2^2+\|\nabla X\|_2^2\) by the
  squared norm of \(f\delta+\mathcal L_X\delta\) for mean-zero shifts.
* `potential_bound` gives \(\|\nabla\Delta^{-1}(V-\bar V)\|_2\le\|V\|_2\).
  Thus `residual_bound` controls the chart's squared mixed residual norm
  by four times \(\|S\|_2^2+\|V\|_2^2\), with no centering imposed on \(V\).
* In `TorusInterpolationChart`, `gauge_component` applies orthogonality
  when adding an error tensor makes the flat gauge output transverse
  and trace-free. `chart_component` bounds each squared L² component of
  the nonlinear momentum correction by 100 times the summed squared
  scalar and vector residuals of the uncorrected free momentum. This uses
  the existing atlas ball and its stability constant.

## From finite differences to a rate

Import `TorusInterpolationDyadic` for `second_bound`. For a real function
differentiable at zero, a bound by \(Bt^{5/4}\) on the absolute second
difference \(f(t)-2f(t/2)+f(0)\) for \(0<t\le1\) implies
\(|f(1)-f(0)-f'(0)|\le10 B\). The proof sums differences of secant slopes
at dyadic arguments and uses \(2^{-1/4}\le9/10\).

These estimates compare norms or remainders under their stated hypotheses.
They do not supply uniform higher derivative bounds for unknown trajectories
or a general existence result for the nonlinear evolution.
