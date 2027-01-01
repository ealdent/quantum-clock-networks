# Faithful finite sampling of a branch meter

Import `SliceBranchFaithful` and open `ADM.Slice.Branch.Faithful`. The hypotheses
are a self-adjoint contraction `K` on `Sample.Hilbert` and `Strict K`, namely
\[
  |\operatorname{Re}\langle v,Kv\rangle|<\|v\|^2\qquad(v\ne 0).
\]
This is a condition on each nonzero vector. It permits endpoint spectrum and
does not require a uniform spectral gap.

`bin_pos` proves strict positivity of every bin on every nonzero vector at
every finite resolution, including the unique identity bin for \(n=0\).
Both \((1+K)/2\) and \((1-K)/2\) have strictly positive quadratic forms,
so they are injective. Their nonnegative integer powers remain injective,
as does each product multiplied by a positive binomial coefficient.
The existing finite POVM estimate \(\|E_k v\|^2\le\langle v,E_k v\rangle\)
then gives the claim.

For every nonempty proper set of bins, `event_pos` and `event_lt` place
its expectation strictly between zero and \(\|v\|^2\). For its effect \(E\),
`event_defect_pos` proves the stronger statement
\[
  \langle v,(E-E^2)v\rangle =
  \langle(1-E)v,E(1-E)v\rangle+\langle Ev,(1-E)Ev\rangle>0.
\]
Indeed both arguments on the right are nonzero. For \(n>0\) the sign vote
accepts the all-success bin and rejects the all-failure bin. Thus `defect_pos`
and `defect_ne` apply to `Vote.effect K n` on every nonzero test vector.
At \(n=0\) the vote accepts its only bin and its defect vanishes.

These statements concern the bounded operators. Establishing strictness for
a particular gravitational meter and relating its defect to the constraint
bracket are separate steps. No lower bound uniform in state or resolution
is asserted.
