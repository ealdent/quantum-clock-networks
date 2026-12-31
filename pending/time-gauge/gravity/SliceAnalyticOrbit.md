# Analytic unitary orbits and the energy cost of return

Assume a strongly continuous complex unitary group U and an entire
Hilbert-valued y with y(z+it) = U(t)y(z). The Stone convention here is
K = iU′(0) on the strong derivative domain. The imaginary directional
derivative is i y′(z), so every y(z) belongs to that domain and
K y(z) = −y′(z). No spectral representation enters.

If K is nonnegative, d‖y(r)‖²/dr = −2 Re⟨y(r),K y(r)⟩ ≤ 0 on the real axis.
Unitarity makes the norm constant on every vertical line. With ‖y(0)‖ = 1
the entire response F(z) = ⟨y(0),y(z)⟩ therefore satisfies |F| ≤ 1 on the
closed right half-plane. F(0) = 1, F(it) is the group return amplitude,
and F′(0) is real with value −E for E = Re⟨y(0),K y(0)⟩.

There is also an exponential lower bound independent of the sign assumption.
Symmetry of K makes ⟨y(t),y(r+s−t)⟩ constant for real t, so
F(r+s) = ⟨y(r),y(s)⟩. In particular F(2r) = ‖y(r)‖². Set
f(r) = exp(rE) Re F(r). Cauchy–Schwarz and a scalar square give
2f(r) ≤ 1+f(2r), while f(0) = 1 and f′(0) = 0. At r > 0 the secant
slope at r bounds every slope at r/2ⁿ from above. Their limit is zero.
Thus exp(−rE) ≤ Re F(r) ≤ |F(r)| for every r ≥ 0.

Theorems in `ADM.Slice.GroupLaw` are split across `SliceAnalyticOrbitBase`
(domain and norm), `SliceAnalyticOrbitResponse` (scalar analytic data),
`SliceAnalyticOrbitReal` (reflection), and `SliceAnalyticOrbit` (lower bound).
The proof is conditional on an entire orbit. Extending a return estimate
to all energy-domain vectors requires a separate approximation argument.
