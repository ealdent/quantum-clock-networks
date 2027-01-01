# Covariant measurements of smooth ADM geometry

Import `ShearCovariant` and open `ADM.Quantum.Shear`. The outcome space is the full smooth metric and scalar configuration space \(Q\) with the point-evaluation σ-algebra `VolumeLaw.cylinders`.

## Assumptions

On a complex Hilbert space let \(M_x\) be a probability law for each unit vector. Each measurable event \(B\) must have one common sesquilinear form \(F_B\) whose real quadratic value on every unit vector equals \(M_x(B)\). This suffices for the Lean structure `POVM`. The constructor `POVM.ofOperators` covers ordinary bounded event operators, including effects that are not projections.

Assume unitary state maps \(U_{P,s}\) implement the smooth shear pullbacks on these probabilities for every profile and parameter,
\[
M_{U_{P,s}x}=(\mathrm{pull}_{P,s})_* M_x .
\]
The proof imposes no continuity, separability, or composition law. Even the one-preparation result `POVM.single_orbit` uses just the probabilities along the specified orbit.

## Conclusion

For each unit vector there exists a smooth periodic profile \(P\) for which all distinct parameter values give orthogonal preparations. Thus each pair has distance \(\sqrt 2\). At every parameter the overlap against the state at that parameter jumps from zero to one. The orbit is nowhere weakly or strongly continuous, and arbitrary phase choices preserve the obstruction. On any nonzero diffuse measure on the parameter line, this orbit fails almost-everywhere strong measurability. Ordinary Hilbert-valued Bochner integration of that orbit is therefore unavailable.

Theorem `Covariant.separable_sector` gives a common profile for an entire separable subspace \(K\). It satisfies
\[
U_{P,s} K \perp U_{P,t} K \qquad (s\ne t).
\]
No nonzero invariant separable sector is possible. In particular a nontrivial representation with this measurement is nonseparable.

## Proof and scope

Probability bounds imply \(0\le\operatorname{Re} F_B(v,v)\le\|v\|^2\) by scaling. If one event has probabilities zero and one on two unit vectors, positivity of its quadratic form and the complement forces their inner product to vanish. Theorem `orbit_singular` supplies such an event for every distinct pair on a single profile. For a separable sector, apply `orbit_singular_sfinite` to the countable sum of normalized laws of a dense family, then use continuity in the input vectors at each fixed shear.

The profile can depend on the state or sector. The conclusion concerns covariance of a normalized measurement on smooth unreduced configurations. It does not exclude gauge-fixed measurements, different outcome spaces such as distributional fields, or quantization on the reduced geometry. No claim is made that every shear is irregular or that the scalar matrix coefficients are nonmeasurable.
