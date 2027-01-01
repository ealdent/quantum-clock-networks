# A weakly null kinetic detector

Import `SplitKinExit`. The declarations lie in `ADM.Split.FlatPair.Kin`.
For M = count n, `u n` is the sum of the centered two-particle probes
divided by 6 M √M. It has norm one for every grid. Its exact pairing with
the embedded vector a K − c Ω is −a d² √M, where K is `value n d kinetic`
and a,c are arbitrary complex numbers. Momentum reflection kills both
mixed derivatives, so this equality retains the phase of a.

Each centered square is a finite sum of Wick words of length two.
The fixed-polynomial vacuum bounds therefore control each probe's
external matrix elements independently of the grid. The normalized
sum pairs with any fixed polynomial at order 1/√M. Density extends this
weak limit to the completion. The unit norm allows the test vector
to move along any norm-convergent family.

For any filter with N tending to infinity, `exit_necessary hN d a c h`
proves that norm convergence of a K − c Ω to any vector forces
‖a‖ d² √M to tend to zero. `exit_with` allows an extra vector whose
projection on the detector tends to zero. The conclusion is necessary.
It does not assert norm convergence when the scale vanishes.
