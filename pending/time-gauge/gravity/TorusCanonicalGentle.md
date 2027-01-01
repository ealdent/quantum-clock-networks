# Reusing the state after a growing ordered experiment

Import `TorusCanonicalGentle` in
`ADM.Quantum.Osgood.Quadratic.Canonical.Cascade`.
Let \(\sum_i A_i^*A_i=1\), \(\sum_i |z_i|^2=1\), and
\(e^2=\sum_i\|A_i y-z_i y\|^2\). For each length-\(n\) record
\(r\), write \(W_r=A_{r_{n-1}}\cdots A_{r_0}\) and
\(z_r=\prod_{j<n}z_{r_j}\). Then `path_energy` proves
\[
\sum_r\|W_r y-z_r y\|^2\le n^2 e^2 .
\]
This retains the phases and also holds for unnormalized inputs. The proof
splits off the first step. Propagating its error through all continuations
preserves its joint norm. The error of the ideal first step followed by
the remaining steps contributes at most \((n-1)e\). The finite Hilbert
sum triangle inequality gives the bound for all \(n\), including zero.

For unit \(y\), `observed_energy` controls **every** record-dependent family
of contractions \(B_r\) by
\[
\sum_r\big|\operatorname{Re}\langle W_r y,B_r W_r y\rangle
 - |z_r|^2\operatorname{Re}\langle y,B_r y\rangle\big|\le 2ne.
\]
The constant-test case `nonselective_energy` controls the state when the
record is discarded. The versions `observed`, `followup` and
`nonselective` allow the simpler bound \(2n|\iota|\delta\) for a
per-letter error at most δ.

For any finite POVM \(F_{r,j}\) chosen from the full record, even with a
record-dependent output count, `joint_povm` verifies the joint effects
\(W_r^* F_{r,j} W_r\). Their first marginal is exactly \(W_r^*W_r\).
Choosing an appropriate signed combination of the second POVM's effects
gives a contraction attaining the ℓ¹ discrepancy on each record. Thus
`reuse_energy` and `joint_variation` bound the ℓ¹ distance of the entire
two-stage law from \(|z_r|^2\langle y,F_{r,j}y\rangle\) by \(2ne\).
There is no factor for the number of possible second outcomes.

All these tests can depend on the experiment size. Reuse is accurate when
\(n e\to0\). For a selected set of records of actual probability \(p>0\),
`conditional` controls the conditional expectation error by \(4ne/p\).
A rare individual record can still disturb the normalized state.
