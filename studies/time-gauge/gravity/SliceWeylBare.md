# Bare radiative encodings under the nonlinear matched evolution

Import `SliceWeylBare`. The results are in `ADM.Slice.Tidal.Fock.Bare`.

## Uniform obstruction

Fix a clock window `w : Window u a`, shear width ρ and δ > 0. Let U denote
`clockU (atPlanck β h) ρ w t` on the neutral space. The estimates below are
uniform for every matched β, both signs of time with δ ≤ |t| ≤ a, and all
sufficiently small h > 0. They concern this full clipped evolution.

For any fixed radiative unit vector ξ, write J_R = `six.physical R`.
The theorem `six_distance` gives

\[
 \sup_{R,\beta,t,|z|=1}\left|
   \|U J_R\xi-z J_R\,\mathrm{flow}(\tau(t))\xi\|-\sqrt{2}
 \right|\longrightarrow 0,\qquad
 \tau(t)=(-4/c)e^{-s}(1-e^{-t}).
\]

Here the supremum notation abbreviates the uniform epsilon statement on
nonempty time windows. `six_limit` permits completely arbitrary functions
R(h), t(h), β(h), z(h) subject to those eventual constraints. No energy
bound on ξ or on the reserve frequencies is needed. `six_any` even allows
a different fixed unit target η, a different reserve parameter S and an
arbitrary real diagonal phase generator ω on the occupations at any time.
`seats` extends this to any two `Lift.Reserve` schemes. For each accuracy
it permits up to a sufficiently small positive multiple of log³(1/h) added
particles on each side, so all schemes with o(log³(1/h)) additions qualify.

## One detector

`detector` uses the orthogonal projection `Escape.project (few N)` onto
occupations with at most N distinct occupied modes, irrespective of their
frequencies and multiplicities. For each ε > 0 there is one N₀ such that
all sufficiently small h admit N₀ ≤ n = `Pair.level h`. For every integer
N between N₀ and n¹⁴ the yes probability is below ε on U J_R ξ and above
1−ε on J_S `(Lift.move ω τ η)`, simultaneously for every R,S,ω,τ and
every indicated frame and time. Thus a fixed N₀ works at a prescribed
accuracy, while the state-independent schedule N=n gives limiting contrast
one for each fixed pair of radiative states. This is a global projection
on the physical Hilbert space. Its realization from a finite local apparatus
is a separate question.

## Bounds and proof

Let \(b=\min(1,\sinh(\delta)/(2\cosh a))\) and
\(\gamma=b^2/8192^3\). For arbitrary unit x,y of mean total particle
counts at most B,M, `overlap_price` and `price` give

\[
\begin{aligned}
\gamma\log^3(1/h)|\langle y,Ux\rangle|^2 &\le 8B+2M+3,\\
\gamma\log^3(1/h)\|\Pi_{\mathrm{few}(N)}Ux\|^2 &\le 8B+2N+5 .
\end{aligned}
\]

All budgets, states and support sets may depend on h and t. In particular
`cap_distance` and `mean_distance` apply to moving entangled states without
a fixed momentum cutoff. The second inequality also permits unbounded
occupation numbers within a few modes on the target side.

* `Mass` bounds the sum of the initial pair vacuum deficits by B, counting
  each occupied pair at most once per occupation. `Cube` chooses n¹⁵ sites
  of frequencies in [n⁵,4n⁵]. The exact disk amplitude at each such site
  has modulus at least b eventually, uniformly in the time window.
* `Control` uses `Edge.energy_from` at launch zero and the physical pair
  equations. For B ≤ n¹⁵, the total squared lowering residual on this cube
  is at most 1/2 + 4B. Polynomial factors in n from the mode cap and the
  size of the cube are absorbed by exponential accuracy. When B > n¹⁵
  the trivial norm bound suffices.
* `Collective` multiplies each truncated lowering map by b divided by its
  disk amplitude, then sums them to W. Distinct sites commute with each
  other's adjoints. Hence \(\|W^*y\|^2\le n^{15}(M+1)\). Testing the
  collective residual against y gives the first estimate. The second uses
  the sparse-sector source bound instead. Both use
  \(\log^3(1/h)\le8192^3 n^{15}\) eventually.
* `Seat` approximates arbitrary unit vectors by normalized vectors with a
  finite particle cap, with no restriction on momentum support. The reserve
  isometries add exactly their specified number of particles, six for J_R.
  Diagonal phases preserve the cap. All approximation errors are uniform
  because these maps and the full evolution are isometries.

At t=0 the same encoding agrees exactly. The proof gives no such obstruction
on arbitrarily shrinking time windows. It leaves open comparisons after a
time-dependent change of the many-mode vacuum or through a restricted set
of observables.
