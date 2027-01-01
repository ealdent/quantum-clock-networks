# The metric rate on the joint stationary quotient

Import GravJointRate. The results live in ADM.Quantum.GravJoint.Rate.
Fix the previously constructed stationary test domain and a critical
profile. Use the independent exponential priors on variance \(T>0\) and
Chern label \(\theta>0\) of GravJoint. Write \(x=\log T\), \(c=3/2\),
and let \(P\) denote the packet map. The Hilbert space is the completion
of the simultaneous linear constraint quotient in this chosen norm.

## Strong group and generator

For every real \(s\), the unitary evolve acts almost everywhere by

\[
  (U_s\Psi)(t)=
  e^{cs/2-(e^{cs}-1)t/2}\Psi(e^{cs}t).
\]

Here \(\Psi(t)\) is a full vector in \(L^2(\mu_\theta)\). The factor
accounts for the change in the exponential prior. The group is jointly
continuous in state and parameter. The convention is \(U_s=e^{isA}\).
On every packet,

\[
  \left.\frac{d}{ds}U_sPp\right|_{s=0}
     =iP(\mathrm{conjugate}\ p),\qquad
  A=-ic\left(t\partial_t+(1-t)/2\right).
\]

The equality uses the actual corrected metric operator of GravReading.
It follows first for all lifted stationary tests, then by induction for
all joint tests. The operator respects the exact constraint span.
The closure of the graph of these pairs is single-valued, densely
defined, self-adjoint, and equals the entire strong derivative graph after
the displayed factor of \(i\). It is independent of the critical profile
once states are identified in the same two-label Hilbert space.

The key argument for graph equality is in GravJointRateRange. Integrating
the unitary orbit and passing to the closure gives strong derivatives
there. A vector orthogonal to either shifted range \(x\pm iAx\) would
give, against each Chern monomial, a variance amplitude with a non-real
eigenvalue for the one-coordinate self-adjoint generator. Every component
therefore vanishes. The shifted norm identity
\(\|x\pm iAx\|^2=\|x\|^2+\|Ax\|^2\) also makes those ranges closed.
Surjectivity then gives self-adjointness and the reverse graph inclusion.

## What the readings detect

The actual test operators theta and detector are represented by their
coordinate multipliers. The full multiplication graphs obey
\(\theta U_s=U_s\theta\) and \(T U_s=e^{-cs}U_sT\), including the domain
statements. The two commuting families of sharp event projections are
normalized, self-adjoint, multiplicative on intersections and weakly
countably additive. All Chern projections commute with the group and
preserve the generator graph. Every log-variance event translates by
\(-cs\) on states. For the normalized seed one threshold \(b\) gives

\[
  \Pr_s[x>b]=\exp(-\exp(b+cs)).
\]

For every nonzero initial vector, any two distinct parameters have
different upper-tail weights at some threshold. Otherwise the finite
upper-tail function would be periodic with a nonzero period, yet its two
limits are zero and the squared norm. This also rules out a return up to
any pointwise phase, including one depending on both coordinates, and
even up to arbitrary changes that preserve each variance fibre norm.
In particular the generator has no Hilbert-space eigenvectors.

This is a physical dilation observable of the stated stationary quotient,
with the priors and divergence correction supplied. It does not produce
a preferred trajectory, a preferred measure, a new Hamiltonian constraint,
or an intrinsic origin of time. Separation means distinct probabilities
for a known state. A single trial need not identify the parameter.
