# Uniform oscillator comparison on the full Einstein chart

`ADM.Quantum.Osgood.Quadratic.taylor` proves that for each clipping window there is one finite \(C>0\) such that every \(d=(r,q,p)\) in its closed domain satisfies
\[
 \left| -\frac4c H(d) + \frac{e^r}{c}
 \big(\mathrm{stiffness}(q)+4e^{-4r}\,\mathrm{mass}(p)\big)\right|
 \le C\,\mathrm{vacuumEnergy}(\mathrm{weaken}\ d)^{9/8}.
\]
All masses and stiffness on the left use the weak-chart coordinates. The positive comparison energy on the right also contains the position mass.

The derivative of this difference on the ray \((r,tq,tp)\) is exactly `vacuumRemainder` tested on \((0,q,p)\). Its value at the ray origin vanishes by the actual finite-chart factorization. The rate estimate `rapid_remainder w 2` bounds each band by a common constant times the comoving size to power \(5/4\) times the fourth inverse power of its frequency. Pairing with the test direction supplies one further factor of comoving size.

`TorusQuadraticTaylorBands` justifies that pairing using `TorusAtlas.weak_pair`, grouping the two quadratures per site, summing all five shears, and passing the uniform finite estimate to the limit. This works because the relevant derivatives factor through the weak chart. Approximating the full input in its original supremum norm would be unjustified. The scalar mean-value theorem on the ray and `comoving_bound` then yield the exponent \((1+5/4)/2=9/8\).

This estimate compares classical symbols uniformly before quantization. It assumes no quantum propagation statement or particle cutoff.
