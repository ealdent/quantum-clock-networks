# A stationary control for a calibrated physical probe

`ADM.Quantum.Osgood.Quadratic.Control.detector w F n m` tabulates a path
\(F(t)\) at the \(n+1\) fixed Bernstein nodes, decoded with the inverse of
\(-\tanh t\) clipped to the known clock window. Write \(T_m\) for
`Pointer.read m` and \(W_{n,k}(T_m)\) for its binomial effects. The detector

\[
 G_{n,m}=\sum_{k=0}^n W_{n,k}(T_m)
     F\bigl(\mathrm{decode}_a(2k/n-1)\bigr)
\]

has no dependence on the queried time, Planck parameter, matched frame or
input vector. The formula above is for positive degree.

The path must have a common finite wave support \(A\), norm at most one,
and be strongly continuous. Once the pointer band misses \(A\), the
pointer commutes with every target on that region. The result has support
inside the union of the two regions, is a contraction, preserves
self-adjointness and positivity, and preserves exact normalization of
finite POVMs. No commutation between different target effects is required.

## Error and order of limits

`estimate` bounds the limiting action error by the pointer residual times
`Bernstein.cost n`, plus the variation of the transported target in a
signal neighborhood of radius \(\delta\), plus \(2M/(n\delta^2)\) when
\(\|x\|\le M\). Compactness supplies a common neighborhood over inputs,
times and an optional jointly strongly continuous compact parameter family.

For each positive tolerance and compact set of inputs, `limit` holds
eventually in \(n\), then eventually in \(m\). `actual` adds an eventual
small-\(h\) limit for the nonlinear Heisenberg pullback to the same
transported target. `calibrated` compares directly on the physical output,

\[
 \|(G_{n,m}-F(t))X_h(t)x\|<\varepsilon ,
\]

for all matched frames, all inputs in the specified compact set and every
reading in the window. `family_limit`, `family_actual` and
`family_calibrated` give simultaneous thresholds for compact families of
paths. The proof uses the fixed-support family estimate, so continuity in
operator norm is unnecessary. It gives no unrestricted joint limit in
degree, pointer resolution and \(h\).
