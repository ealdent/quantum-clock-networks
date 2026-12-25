# Closing the apparatus under all allowed operations

The previous [clock-blindness identity](../../jt-observer/geometry/README.md) applied to a specified effect. Here we identify a set of operations supplied or generously granted to an observer of the free finite diamond, and ask whether **using any combination of them** can enlarge the detectable set. This is the relevant test when a proposed apparatus is far more complicated than one reading.

## 1. A deliberately generous class

Work on the packet space with $S=\log(u_*/L)$ a multiplication operator. Include all internal material registers in the multiplicity space. Let $\mathcal Z$ be the bounded scalar functions of $S$. Include as primitive effects and operations:

1. Reading bins or smooth functions of geometry $S$.
2. All bounded matter operators defined at a fixed affine fraction, together with their changes of coordinates to the affine frame and upper-port effects pulled back by the [exact characteristic relation](../free/README.md). Their frames may depend arbitrarily on $s$.
3. Bounded spectral operations on all [compensated dilaton probes](../imprint/README.md) and their jointly generated algebra. In particular, $-\int h''\Phi=T(h)$ is a fractional matter observable. We even allow use of these operations without first explaining how to build them.
4. Other spectator variables, including arbitrary preexisting records and correlations, provided the admitted primitive operations still act independently within each value of $s$. In fact the argument permits arbitrary normal operations on the spectator factors with that property.

For the field-theory test in [the continuum study](../continuum/README.md), all the smooth interior linear dilaton probes obtained there with finite stress variance under the specified ambient vacuum and separate commuting gain assumption are of the compensated form on one ray. Do not infer that every possible gravitational or nonlinear observable has been classified. In particular the boundary degrees of freedom and collective cancellation among correlated rays need separate treatment.

## 2. Closure theorem

Every primitive listed above commutes with $\mathcal Z$. Therefore so do finite sums, products, adjoints, and their bounded strong or weak operator limits. Indeed commuting with a fixed bounded operator is a weakly closed linear condition, and $\mathcal Z$ is closed under adjoints. Thus the full generated von Neumann algebra lies in $\mathcal Z'$. Allowing arbitrary configurations of these operations cannot build an effect connecting two distinct clock bins.

Consider any specified unread geometric measurement with operators $m_\alpha(S)$ and $\sum_\alpha |m_\alpha(S)|^2=I$. For every effect $E$ in the generated algebra,
$$
\mathcal D^*(E)=\sum_\alpha m_\alpha(S)^\dagger E m_\alpha(S)=E .
$$
The same proof applies to an integral over outcomes. A candidate composite measurement described by operation elements $B_j$ in this algebra and final effects $E_j$ in it has a pulled-back report $\sum_j B_j^\dagger E_j B_j$ still in the algebra. This explicitly covers reversible gates, coherent conditional control, classical branching and coarse graining if built from the given operations. Whenever conditioned joint data are defined, both numerator and denominator agree. This is an upper bound on access. The closure proof does not posit a physical sequence, independent runs, fresh ancillas, or any controller actually available in the universe.

**Consequences.** The success probability of every such observer is exactly 50% at equal prior odds, for every joint packet state. More data of the same kind cannot fix this. If an independently justified new operation outside the class changes the final effect by at most $\epsilon$ in operator norm, the excess for a binary projection is at most $\epsilon/2$ by the [distance test](README.md). The argument also works on a capped interval because multiplication and its commutant remain well-defined there.

A direct implementation of the earlier two-bin interference gate would evade the theorem. It uses matrix elements $|f_0\rangle\langle f_1|$ between disjoint bins. To produce them it assumed access to gain displacement, precisely the operation subject to the [endpoint implementation test](../continuum/README.md). An algebra of kinematically allowed observables that includes such displacements and a theory that autonomously realizes such a comparison are different hypotheses.

## 3. Why no experiment in an exact sector can repair the problem by itself

For one generalized gain fiber the log-wavefunction in fractional coordinates is $e^{-igs/\hbar}\psi$. Multiplying by a nonconstant clock amplitude does not preserve it. A nontrivial unread projection cannot preserve every branch in the sector. For example, a mixture of log-dependent phases gives a mixture of translated gain values. Pure clock collapse is therefore not a pair of states in the same exact fiber. The 50% score above concerns packets where both alternatives exist. In the strict fiber the second absolute-clock candidate is inadmissible. Relative matter and clock comparisons, on the other hand, can preserve the constraint and still be detectable.

[Algebra.lean](Algebra.lean) verifies closure for finite algebraic expressions and the exact two-answer channel identities in a noncommutative ring. The bounded limit and spectral arguments are written proofs.
