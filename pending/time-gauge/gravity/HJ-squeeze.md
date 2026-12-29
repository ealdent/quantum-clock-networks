# What a comoving tensor sample tells us about time

On the selected Gaussian branch take one independent real position \(x_n\) at each frequency \(k=n+1\) for one polarization. Write \(H=-c/4\), \(a=e^{Ht}\), and \(T=Ha\). In [HJSqueezeFlow.lean](HJSqueezeFlow.lean) the tensor power formula implies

\[
k^3\,\mathrm{Var}(x_n)=H^2+\frac{k^2}{a^2},
\qquad
\mathrm{Var}(\sqrt{k}\,a x_n)=1+\left(\frac{T}{k}\right)^2.
\]

The first equation makes the leading ultraviolet coefficient of the original position variance depend on \(a\). The second removes that dependence. The change \(x\mapsto ax\) itself depends on the unknown scale. The following statements concern a statistic given the comoving sample alone, with no separate value of \(a\). There is no paradox with the singular laws for the original coordinates.

## Exact density on the countable product

Let \(\mu\) be the product of independent standard real Gaussian measures, and \(\nu_T\) the centered independent product with standard deviations \(r_n=\sqrt{1+(T/(n+1))^2}\). Define

\[
w_n(x)=\exp\!\left(\frac{x^2-(x/r_n)^2}{2}\right),\qquad
C=\sup_{F\text{ finite}}\prod_{n\in F}r_n.
\]

Each \(w_n\ge1\). [HJSqueezeFactor.lean](HJSqueezeFactor.lean) proves that weighting a standard Gaussian by \(w_n\) gives \(r_n\) times its wider Gaussian. [HJSqueezeBoxes.lean](HJSqueezeBoxes.lean) integrates the finite products of weights on any box whose constrained coordinates are included in the product. Monotone convergence and uniqueness of countable product measures in [HJSqueezeLaw.lean](HJSqueezeLaw.lean) then give

\[
\nu_T(E)=\int_E C^{-1}\sup_{F\text{ finite}}\prod_{n\in F}w_n(x_n)\,d\mu(x).
\]

For every finite real \(T\), [HJSqueezeTower.lean](HJSqueezeTower.lean) proves

\[
1\le C\le \exp\!\left(\tfrac12\sum_{n\ge0}\frac{T^2}{(n+1)^2}\right)<\infty.
\]

Thus `uniform_domination` gives \(\nu_T(E)\ge C^{-1}\mu(E)\) for every measurable event, while `tower_density` gives the reverse absolute continuity. In particular `same_null_events` proves that every pair of these product laws has identical null events.

## Consequence for an ideal clock

`normalized_law` matches the complete normalized sample to \(\nu_T\) using the actual selected position law in [HJObservation.lean](HJObservation.lean). Multiplication by \(\sqrt{k}\) is invertible and independent of time. Therefore `comoving_ac` gives mutual absolute continuity also for the plain \(y_n=ax_n\) observations. By `comoving_exact` and `no_time_estimator`, a statistic of one complete comoving sample cannot return two distinct almost-sure readings at two times.

The laws can differ and carry statistical information. The obstruction is to perfect recovery from one draw. It applies to this one-dimensional frequency tower, independent positions and the selected Gaussian branch. No assertion about a three-dimensional spectrum, interacting modes or phase-sensitive measurements follows.
