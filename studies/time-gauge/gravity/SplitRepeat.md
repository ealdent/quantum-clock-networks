# A failed third bracket of gravitational constraints

The [pair theorem](SplitGravity.lean) holds on the polynomial test space. On that same space, using the **same operators**, one more spatial translation destroys convergence.

## Experiment

Choose the constant translation \(e=(1,0,0)\), unit lapse and divided bracket \(L(X,Y)=(XY-YX)/i\). Let \(D_j\) and \(H_j\) denote the regulated spatial and normal constraints. Consider \(Z_j=L(D_j,L(D_j,H_j))\).

The independent classical functional is zero. Indeed \(\mathcal L_e 1=0\) even for a density of weight −5, so the first bracket already has zero continuum value. See [triple_classical](SplitRepeatTriple.lean). All three operators in this bracket are gravitational constraints.

Let \(P=-\sum_i\Pi_{ii}(0)\) be the negative trace momentum at Fourier frequency zero and \(\Omega\) the vacuum. Test a fixed combination of matrix elements by \(T(Y)=\langle\Omega,L(P,\cdot)^8(Y)\Omega\rangle\). For grid width \(N=2(j+10)+1\), [triple_test](SplitRepeatTriple.lean) proves

\[
       T(Z_j)=8!\,\frac94\,\frac{N^5}{(2\pi)^2}.
\]

[fixed_pair](SplitRepeat.lean) gives fixed \(r,s\ge 0\) with \(r+s=8\) such that the absolute matrix element between \(P^r\Omega\) and \(P^s\Omega\) is at least this quantity divided by \(2^8\) infinitely often. Thus no finite form limit exists. The trace momentum only specifies the polynomial vectors tested. The proof leaves open which of the nine pairs suffices. The [number probe](SplitEnergy.md) is a separate experiment involving an auxiliary observable.

## Source of the defect

* The trace momentum translates the metric along the identity and fixes momenta. Eight derivatives give \(8!\) times the average of \(\sum p_{ij}^2-\tfrac12(\mathrm{tr}\,p)^2\) for the symmetric momentum. [Reduction](SplitRepeatReduction.lean) includes all determinant factors and checks that curvature contributes nothing to this coefficient.
* Write the translation as an average of Wick-ordered \(p_{ij}(x)q_{ij}(x+y)\) with real weights \(a_y\) of zero sum. The trace test commutes with this translation. The [general identity](SplitRepeatDefect.lean) gives
\[
       T(L(D_a,L(D_a,H_j)))=
       8!\,\frac94\,N^3\sum_y(a_y+a_{-y})^2 .
\]
It vanishes precisely for an odd stencil. The quadrature normalization and the symmetric tensor projection both enter the factor \(9/4\).
* The [actual translation](SplitRepeatStencil.lean) differentiates around a point displaced by eight sites. The weights are \(1/(2h)\) and \(-1/(2h)\) at displacements 9 and 7 with \(h=2\pi/N\). Their reflected sites are distinct on every grid in this sequence. This gives \(1/h^2\) for the sum of squares.

This obstruction concerns the chosen regulator and representation. The vanishing of one test for odd stencils alone cannot establish convergence of a bracket. The pair theorem does not license replacing an inner commutator by its continuum form inside an outer product.
