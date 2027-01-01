# A finite obstruction to preserving vacuum initial data

On every periodic grid with at least 21 sites per side, a **single exact solution** detects a failure of the spatial or mixed constraint brackets for every normalized signed combination of axial placements of the metric. The [classical and quantum alternatives](SplitMixedDichotomy.lean) hold for both curvature prescriptions.

## Why the placement cannot fix both brackets

1. Take the [layer profile](SplitCrossClock.md) on the identity metric. Every single constraint vanishes. If any spatial pair has a nonzero bracket, the common zero set already fails the preservation test.
2. If all spatial brackets vanish at this solution, the entire family of generators agrees, as functions on the full grid phase space, with the one at zero offset. This uses the full transverse test, including profiles that vary with the grid.
3. At zero offset the constant translation fails a mixed bracket with a lapse selected by the defect below. That same lapse works with both normal stencils. The [displaced odd-stencil calculation](SplitDisplacedOdd.lean) identifies the divided commutator expectation in this remaining case, without requiring the separated supports used for the other shifts.

The vector is the displaced vacuum. The quantum result concerns matrix elements of actual finite operators, with nonzero fluctuation scale \(d\) and divisor \(i d^2\). It excludes imposing these generators by declaring this particular vector a joint solution from its first moments. It says nothing about the existence of more general joint states.

## The mixed bracket is a product-rule test

Let \(L\) act linearly on grid functions, let \(B=L^*\) for the mean pairing, and assume that both annihilate constants. Apply \(L\) componentwise to the metric and pair with momentum to form the [translation generator](SplitTransport.lean) \(D_L\). At identity metric its bracket with the normal probes the pure momentum direction \(BP\). In particular one can use [signed combinations](SplitKernelMove.lean) of translated differences.

Set \(p=t=1,b=0\) in the [axial data](SplitAxialShell.md) and allow any axial profile \(a\). On these solutions [the exact formula](SplitMixedBase.lean) is
\[
 \{D_L,H[f]\}=2\,\operatorname{mean}\{ f[\,2aBa-B(a^2)\,]\}.
\]
The factor comes from differentiating the actual kinetic density. The metric is stationary under this translation at the identity, so the curvature term does not enter. Testing with all lapses forces the square rule. For any indicator \(a\), it reduces to \((2a-1)Ba=0\), hence \(Ba=0\). The indicators of level sets span every axial array. Thus [preservation is equivalent](SplitMixedRigid.lean) to \(B\) annihilating **every axial profile**. This argument needs neither locality nor translation invariance of the linear operator. It uses ordinary pointwise multiplication.

For comparison, [Kato, Sakamoto and So](https://arxiv.org/abs/1212.1533) analyze the lattice Leibniz rule and locality in finite volume, including alternatives that change the product [[1]](https://consensus.app/papers/so-leibniz-rule-locality-and-supersymmetry-on-lattice/w:2115003e-770c-4b9c-8fdc-4eb42a9b80a0/?utm_source=chatgpt). The implication from the vacuum brackets and the quantitative tests here depend on the gravitational densities and the choice of generator. They do not rule out every finite formulation of gravity.

## Fixed tests and uniform tests give different answers

With the local centered stencil, the fixed smooth functions \(a=\cos x_0\), \(f=\sin(2x_0)\) give [the exact bracket](SplitMixedSmooth.lean)
\[
 J_h=\frac{\sin h\,(1-\cos h)}h >0,\qquad J_h/h^2\to \tfrac12,
\]
where \(h=2\pi/N,\ N\ge21\). All spatial brackets vanish on this solution. The [Fourier calculation](SplitPointChain.lean) therefore diagnoses the mixed bracket alone.

A stronger test keeps all amplitudes bounded. For **every** such dual pair \(L,B\), [`regular`](SplitMixedUniform.lean) constructs smooth vacuum profiles with \(|a|\le1/2\), all momentum components bounded by one, and a smooth lapse \(1\le f\le3\). Both mixed brackets have magnitude at least
\[
  |\operatorname{mean}(\cos x_0\, L\sin x_0)|.
\]
[Round the signs](SplitMixedRounding.lean) of the response on the cosine's level sets. The resulting \(a=\pm1/2\) on the grid makes the square term constant. The [smooth lift](SplitRoundLift.lean) keeps the bound everywhere, and adding a constant to either sign of the detecting lapse preserves at least one absolute response. The lifted data solve the continuum constraints and give admissible samples on every grid.

For the centered derivative the lower bound is \(\sin(h)/(2h)\to1/2\). [`quantum_gap`](SplitMixedGap.lean) proves that for every nonzero sequence of fluctuation scales and every \(c<1/2\), both divided commutator expectations exceed \(c\) in magnitude on an admissible choice at each sufficiently fine resolution. There is no common derivative bound in this construction. Fixed smooth test convergence and a nonzero gap uniform over amplitude-bounded inputs are compatible.
