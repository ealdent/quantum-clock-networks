# Can a physical reference reproduce a single graviton clock?

On the unit cubic three-torus a radiative quantum with momentum \(e_0\) ticks at angular frequency \(1\) in conformal time. Its total momentum excludes it from the subspace invariant under rigid translations. Could two invariant states simulate the vacuum and this one-graviton state, including their relative evolution?

**Exact simulation fails on every interval of positive length.** Accurate simulation is possible, but both states must put asymptotically all their probability above every fixed free energy cutoff. This is a constraint on a physical reference made of the same free gravitons. A reference with independent dynamics would have to be tested separately.

## Finite observation, arbitrary common scalar

Write \(U_t\) for the [free radiative evolution](SliceWeylLocal.md), \(E_\mu\) for the sum of the Euclidean lengths of the occupied momenta, and \(P_\mu\) for their vector sum. Neutral means \(P_\mu=0\) on the support. The [parity theorem](SliceWeylParity.md) excludes every rational \(d\notin 2\mathbb Z\) from the neutral energy gaps. The following argument works for **any** missing gap \(d\).

Fix \(T>0\). In `ADM.Slice.Tidal.Fock.Escape`, [`Clock`](SliceWeylEscapeBound.lean) requires two neutral unit vectors \(v,w\) and a single function \(z\) such that for every \(t\in[0,T]\),
\[
 \|U_tv-z(t)v\|\le b,\qquad
 \|U_tw-z(t)e^{-idt}w\|\le b.
\]
There is no orthogonality requirement and no continuity, modulus or group condition on \(z\). The proof never integrates this function.


A nonzero coordinate \(v_\mu\) constrains the common scalar to within \(b/|v_\mu|\) of \(e^{-iE_\mu t}\). [`Tracks.bound`](SliceWeylEscapeTrack.lean) then forces \(w\) to follow the missing energy \(E_\mu+d\) within \(2b/|v_\mu|\). For any other neutral radiative occupation \(\nu\), putting \(a=E_\nu-E_\mu-d\) gives
\[
 \int_0^T |e^{-iat}-1|^2dt
 =2\left(T-\frac{\sin(aT)}{a}\right)>0.
\]
This is at least \(T\) for \(a>2/T\). The remaining occupations form a [finite set](SliceWeylLow.md), because every allowed nonzero lattice quantum costs at least one and only finitely many can fit below a fixed energy. This is where the exclusion of zero modes matters. The integral has a positive lower bound uniform in \(\nu\). Summing first over finite sets weighted by \(|w_\nu|^2\) and using unit mass proves [`mismatch`](SliceWeylEscapeFloor.lean).

Consequently [`one_bound` and `window_bound`](SliceWeylEscapeBound.lean) give
\[
 |v_\mu|\le C_{\mu,T,d}b,\qquad
 \sum_{E_\mu\le B}|v_\mu|^2\le C_{B,T,d}b^2.
\]
Interchange \(v,w\), multiply \(z\) by \(e^{-idt}\), and use the missing gap \(-d\). This proves the same bounds for \(w\). The constants can grow with the cutoff. This does not imply a power law for the energy required to reach an error \(b\).


## Consequences and a weaker measurement test

[`both_escape` and `both_energy`](SliceWeylEscape.lean) give loss of every bounded energy window as \(b\to0\), and divergence of each mean free energy for states in the generator domain. At \(b=0\) a unit vector cannot have every coefficient zero. In particular [`no_isometry`](SliceWeylEscape.lean) rules out a complex-linear isometry \(J\) of the full radiative space into its neutral sector with \(U_tJ=z(t)JU_t\) throughout the interval. [`clock_of_simulation`](SliceWeylEscape.lean) uses only the vacuum and a single unit wave. This conclusion concerns a common encoding of states, with the same dynamics on the output and input.

One can instead ask for a detector signal at a specified frequency. The [line theorem](SliceWeylLine.md) classifies all rational frequencies of nonzero long-time coefficients. For a varying neutral preparation and a varying contraction, a forbidden peak of size at least \(a>0\) over ever longer intervals requires at least \(a^2/16\) of the probability above any fixed cutoff eventually. See [the finite-time inequality](SliceWeylLineCost.md). Partial loss of low energy probability is enough for this weaker conclusion.

All energies here are the dimensionless free sums \(E_\mu\). Divergence in these units alone says nothing about the limit of \(\hbar E_\mu\) if \(\hbar\) also varies. No interacting propagation or bound on gravitational backreaction follows from these tests.
