# A sharp distinction between fixed experiments and unrestricted state simulation

In the translation-neutral free theory the [corrected reference](SliceWeylCorrect.md) simulates free evolution on every fixed input, for intervals growing faster than any *specified* power of the energy budget. An observer who can choose the input **after** the encoding is specified faces a different problem.

Let \(J\) be **any** complex-linear isometry from the full radiative Fock space into its neutral subspace, \(U_t\) the free flow, and \(I=[l,r]\), \(l<r\). There is no requirement that \(J\) act diagonally on occupations, have finite carrier count, or respect any energy bound. Compare
\[
 x=J U_t v,\qquad y=U_t J v.
\]
The two vectors lie in the same physical subspace. One first evolves the input and then encodes it. The other first encodes the input and then lets it evolve.

## The counting argument

Write \(N(B)\) for the number of radiative occupation lists with energy at most \(B\), including the empty list, and \(N_0(B)\) for their neutral subset. Zero-frequency modes are absent. The lattice dispersion is \(|k|_2\), with both polarizations. The [Gibbs estimate](SliceWeylGibbs.md) proves
\[
   N(B)\le C_s e^{sB}\qquad\text{for every }s>0.
\]
Add \(j=0,\ldots,m-1\) copies of one unit wave of a chosen sign to each neutral list. Total momentum identifies \(j\), then cancellation of multisets recovers the list. Thus \(mN_0(B+M)\le N(B+M+m)\).


For each fixed allowance \(M\), each \(d>0\), and every lower cutoff, there is a larger \(B\) for which \(N_0(B+M)<dN(B)\). Otherwise choosing \(md\ge2\) and a positive step \(M+m\) would force a doubling at each step, contradicting the bound for sufficiently small \(s\). This is [a subsequence argument](SliceWeylScarce.md). No asymptotic formula for the density of states is needed.

## Uniformity up to a common scalar

Suppose for all basis inputs and all \(t\in I\) we had \(\|y-z(t)x\|\le b\) with some common scalar \(z(t)\) and \(|z(t)|\ge a\ge0\). Then [`lower`](SliceWeylUniform.lean) gives \(b^2\ge1+a^2\). In particular the worst-case vector error is at least \(\sqrt{2}\) for a common unit phase. For arbitrary scalar it is at least one, attained by using zero.

To see why, suppose \(b^2<1+a^2\). The scalar lies in the compact annulus \(a\le|z|\le1+b\). Cover it by finitely many sufficiently small balls of radius \(\eta\) centered on the annulus. At each center \(c\), the set of times passing every basis test with error at most \(b+\eta\) and fixed scalar \(c\) is closed. They cover the interval, so one contains a subinterval of positive length. Thus [the common scalar can be fixed on a shorter interval](SliceWeylUniformPatch.lean) while retaining \((b+\eta)^2<1+|c|^2\). No measurability of the original scalar is assumed.


On a subinterval of length \(\ell\), a frequency discrepancy \(|\omega|>M\) contributes at least
\[
   \ell(1+|c|^2)-4|c|/M
\]
to the integrated squared error per unit spectral weight. This exceeds \(\ell(b+\eta)^2\) for large fixed \(M\). The [window estimate](SliceWeylUniformWindow.md) therefore forces some fixed fraction \(d>0\) of every output to lie within \(M\) of its input energy. Applying [Bessel's inequality](SliceWeylUniformCount.md) to all orthogonal inputs through energy \(B\) gives \(dN(B)\le N_0(B+M)\) for every \(B\), a contradiction.

## A yes/no experiment, insensitive to any individual phase choice

[`discrimination`](SliceWeylUniformExperiment.lean) proves the following for every such \(J,I\) and every \(\epsilon>0\). There exist \(t\in I\), a unit **pure** input \(v\) supported in some finite energy band and a projection \(P\) on the physical neutral Hilbert space such that
\[
   \Pr(P\mid J U_t v)=1,\qquad \Pr(P\mid U_t Jv)<\epsilon .
\]
The proof uses the rank-one projection onto \(x\). A vector norm discrepancy alone would be insufficient since two vectors differing by a scalar phase give identical measurement probabilities.


For each \(t\), the overlaps \(\langle x,y\rangle\) over finite-band unit inputs form a [convex set](SliceWeylRange.md). Suppose all had modulus at least \(\eta>0\) throughout the interval. The nearest point \(p_t\) of the closed overlap set to zero would satisfy
\[
  \operatorname{Re}(\overline{p_t}\langle x,y\rangle)\ge |p_t|^2,
  \qquad
  \|y-p_t x\|^2\le 1-|p_t|^2\le1-\eta^2 .
\]
This [common scalar](SliceWeylUniformDisk.lean) violates the lower bound. Hence a single pure input has overlap below \(\sqrt{\epsilon}\), giving the probabilities above. No ancilla is used.

The time, test input, energy cutoff and projection can depend on the encoding and requested discrimination. The detector may act globally on the neutral space. The theorem does not require low-energy access, a spatially local implementation, or a fixed detector across the sequence of encodings. The [separate nonlinear test](SliceWeylNonlinear.md) uses a different limit and a different generator.
