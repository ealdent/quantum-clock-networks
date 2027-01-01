# Free readings on the neutral gravitational carrier

The entry point is `import TorusCanonicalRadiation` in
`ADM.Quantum.Osgood.Quadratic.Canonical`. Let \(I_R=J.\mathrm{physical}(R)\) be
the isometry for any fixed reserve law. Write
\(V_r=\mathrm{Fock.flow}(r)\), \(r(t)=(-4/c)e^{-s}(1-e^{-t})\).
For a bounded radiative operation \(B\), the target at log time \(t\) is
\(V_{-r(t)}B V_{r(t)}\). The operator on the physical space is the finite
instrument `carrierOp J R L B` conjugated by the full rotation `light s c t`.

`radiation_family` proves that the difference on \(I_R x\) from the embedded
target applied to \(x\) tends to zero in norm. The bound is uniform on compact
input sets, bounded log-time intervals, and strongly continuous, uniformly
bounded families on a compact parameter space. The thresholds for \(R\)
and the finite radiative label set \(L\) are independent. An eventual statement
in their product order means every \(R\ge R_0\) and every \(L\supseteq L_0\).
The physical sites used to code those labels can change with \(R\).
`radiation_beam_family` gives the same conclusion between arbitrary endpoints
\(p,q\), with \(r(q)-r(p)\). The two `_limit` versions concern a single fixed \(B\).

The proof cancels the reserve phase exactly before passing to the limit.
For \(y=V_{-r}B V_r x\), phase-corrected reserve dynamics \(D_R(r)\), and
physical operation \(P\), `radiate_estimate` bounds the error by

\[
 \|P\|\|(D_R(r)-V_r)x\|
 + \|P I_R V_r x-I_R B V_r x\|
 + \|(D_R(r)-V_r)y\|.
\]

All three comparison vectors come from the limiting motion. Their compact
ranges give a common threshold without any continuity of the reserve with
respect to its integer index.

`radiation_product_family` and `radiation_commutator_family` apply to two
independently chosen times and operations, in the stated order. The second
operation sends the limiting compact input set into another compact set.
The first operation has norm bounded by its radiative norm. Subtracting the
two ordered estimates proves the commutator result. `radiation_commutator`
specializes it to a fixed pair.

These are strong compact-input estimates for bounded operations in the free
motion. They give neither operator-norm convergence over all unit inputs nor
a common finite carrier for every accuracy. They make no assertion here
about unbounded tidal fields or the nonlinear clock dynamics.
