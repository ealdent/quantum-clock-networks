# What the scale clock measures

The [analytic construction](LatticeChart.md) solves the nonlinear vacuum constraints on a finite set of independent gravitational wave coordinates. The correction can have infinitely many Fourier harmonics. For one nonzero branch \(c\), the reconstructed data agree when additional coordinates are set to zero, on every common domain. This holds for [all mixed derivatives of the Hamiltonian](LatticeCompatibility.md) as well.

## A clock on the reduced initial data

Write \(d=(r,x,p)\), \(q=e^{2r}(\delta+F(x))\), where \(F\) is flat trace-free and transverse. The chart fixes a flat reference metric and a choice of spatial gauge. Then
\[
 R_y(q) = \tfrac12\log\!\left(\frac{\delta^{ij}q_{ij}(y)}{3}\right)=r
\]
at **every** point \(y\), even after any spatial translation. This is a reading of the metric itself in this gauge. It is generally different from one third of the logarithm of the volume. The quadratic change in the determinant matters for inhomogeneous data.

Import `LatticeDynamics` and open `ADM.Quantum.LatticeChart`. With `u : Chart S s c`, `u.evolve` constructs a family of solutions on a common open interval about each initial reading, with joint continuity and a Lipschitz bound in the initial data. `History` specializes [the canonical evolution](LatticeChartFlow.md) to the actual Hamiltonian and the open box of this chart. Every such history has the following properties.

* `History.read` and `History.separates` give the clock reading and show that a translation cannot identify two different instants.
* `History.vacuum` gives the exact vacuum criterion at every instant. It is the vanishing of the three translation charges of the initial data.
* `History.tangent` identifies the velocity as a characteristic of the pulled-back ADM form with unit clock speed. Subtracting the volume differential leaves the one-form \(p\,dx-(-4/c)H\,dr\). [The characteristic calculation](LatticeCharacteristic.md) tests all the linearized smeared constraints on the chart. At the symmetric background a linearized solution may fail to be the velocity of any exact curve.

[Uniqueness up to translations](LatticeQuotient.md) holds for entire differentiable characteristic curves, even where the stabilizer is nontrivial. In concert with `u.evolve` this supplies local histories of the reduced variational problem. No choice of a differentiable lift of the angles is needed.

## A limit of this clock

Pulling the action back to a family before varying it removes some equations. The metric reading, constraint preservation and uniqueness here refer to this pulled-back variational problem. [The shear test](LatticeGauge.md) finds exact vacuum data arbitrarily close to the background where **no nonzero lapse** can realize such an evolution in the full theory. Changing the unphysical translation velocity cannot restore that equation.
