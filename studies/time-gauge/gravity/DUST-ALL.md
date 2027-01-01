# From all joint dust solutions to uniform time

Throughout, \(W\) is the joint kernel of the prescribed spatial generators
on the ADM polynomial wave domain. Let \(H_1\) be the unit-lapse
Hamiltonian restricted to \(W\). The following statements hold for
every interaction and cosmological constant in the model.

## Exactly which histories are summed

In `DustAllData.lean`, `ADM.Quantum.Dust.formalEquiv` identifies
\(W\) with the homogeneous formal solutions of both dust equations. The inverse evaluates the zeroth coefficient at profile zero.
For every \(p\in W\) and every spatially constant profile \(T(x)=t\),
the exact coefficient as a wave is
\[
  q_n[T]=\frac{(-it)^n}{n!} H_1^n p\in W.
\]
Here \(q_n[T]\) already contains the power of \(t\).

`DustAllHistories.lean` proves `ADM.Quantum.Dust.all_histories`.
For the chosen energy representation \(J\) from the full tower
decomposition and its bounded self-adjoint extension \(A\), it gives
\[
   \sum_{n=0}^{\infty} J q_n[t]=e^{-it A}Jp
\]
in Hilbert norm. `Solution.all_histories` applies the same statement to
any formal solution and identifies its unique datum. `Recovered.strong`
characterizes the sum as the unique strong Schrödinger trajectory with
that datum. For any nonzero datum, `Recovered.positive` and
`Recovered.separate` give positive norm at every time and distinct rays
at distinct times.

The completion adds initial vectors. By `limits_of_histories`, every
strong solution in the completion is a uniform limit on the entire
real line of sums of joint formal solutions. This uses unitarity to
keep the initial approximation error constant at all times. The
approximants are summed histories, with no uniform-in-time assertion
for their finite Taylor truncations.

## Nonconstant profiles and calibration

The spatial dust equation differentiates the clock profile along the
shift and compensates the action on the fields. At each configuration
\(z\) this means
\[
  \left.\frac{d}{dr}q_n[T+r\mathcal L_X T](z)\right|_{r=0}
       = -i (D(X) q_n[T])(z).
\]
For a nonzero datum, the field constraints alone hold at every order
exactly when the profile is constant. This is
`Recovered.fixed_profile`, which uses the first coefficient obstruction
from `DustRigidity`. The formal joint equations remain valid for every
smooth profile. The Hilbert sum above applies to uniform profiles.

`DustAllReadings.lean` proves `lebesgue_readings` for every nonzero
vector of the complete space on any compact interval \([a,b]\) with
\(a<b<0\) and Lebesgue measure. From binary transition probabilities
\(P_{ij}\) on a fully sampled orbit, the gap \(\sqrt{1-P_{ij}}\) satisfies
`Pace.Fits` for the evolution parameter. Every other fitting assignment
differs by an affine transformation with nonzero slope. This leaves the
origin, unit and orientation free. `Recovered.calibration` accepts
arbitrary nonzero phase and normalization choices for each preparation,
and works for any band with decaying amplitudes. It assumes the data
cover a whole orbit. The choice of energy measure and basis, local
dust positivity, and a physical implementation of the projection
measurements are outside these results.
