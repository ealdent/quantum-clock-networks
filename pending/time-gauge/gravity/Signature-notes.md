# Can real internal mixing reverse the electric bracket?

**No.** Keep the spatial Lie derivative and the operator convention
$-i$ times directional differentiation. Let $F_f$ be the density-two
electric normal in [ElectricAlgebra](ElectricAlgebra.lean). Take
$H_f=-iD_{M F_f}+V_f$ with any constant real $3\times3$ matrix $M$,
including singular matrices, and any complex polynomial multiplication
term $V_f$ on the common wave domain.

[Grain, p. 5, Eqs. (1)–(3)](https://arxiv.org/pdf/1606.03271#page=5)
gives the sign convention used here. With the displayed order of the
spatial brackets, the Lorentzian target shift is
$G(f\,dg-g\,df)$ for a positive spatial structure tensor $G$.
The Lean theorem `reversed_shift` checks that taking $G$ to be the
electric metric yields exactly the negative of the project's existing
shift. `no_reversal` excludes this sign change.

At the constant identity triad use $f=1$ and $g=2-\cos x^k$ for each
coordinate $k$. These lapses are positive. At the origin $dg=0$ and
the Hessian selects one axis, so spatial derivatives of $G$ drop out.
Write $Q=G(0)$ and $K_k v=e_k\times v$. In internal row and spatial
column order the normal bracket gives $(M K_k)^2$ and the spatial
target gives $Q_{kk}I-e_k(Qe_k)^T$. Four entries per axis suffice.

If $Q$ is symmetric and every diagonal of $M$ is nonzero, the transverse
entries force $M$ symmetric and $Q=-\operatorname{adj}M$. Thus
$\det Q=-(\det M)^2$. If a diagonal vanishes, a principal two-coordinate
minor of $Q$ vanishes and direct expansion again gives a negative square,
possibly zero. Positive definiteness at this single point is impossible.

The witness uses a centered component of the electric field at the origin.
It vanishes at the identity triad while retaining its first derivative.
The multiplier terms in the commutator and any scalar correction on the
right therefore vanish on this test. The result concerns off-shell
equality on the polynomial domain containing this frame. It leaves open
other principal parts, complex variables, different domains and closure
only on physical states.

## Verification manifest

The four modules use namespace `ElectricSignature`. The last column counts
the printed axiom reports.

| Module | Direct project dependencies | Reports |
| --- | --- | ---: |
| [SignatureMatrix](SignatureMatrix.lean) | Mathlib only | 4 |
| [SignatureFields](SignatureFields.lean) | SignatureMatrix, FluxSectors | 5 |
| [SignatureSymbol](SignatureSymbol.lean) | SignatureFields | 5 |
| [SignatureQuantum](SignatureQuantum.lean) | SignatureSymbol, Cosmological | 7 |
