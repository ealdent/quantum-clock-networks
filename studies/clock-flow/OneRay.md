# Even one shared solution leaves a continuum of laboratories

[Study 26](README.md) · [What a laboratory means here](StaticChoice.md) · [Near stationarity](PhaseGap.md)

**Suppose every supplied Hermitian operator has a particular state vector as an eigenvector.** The operators may be numerous, noncommuting and known exactly. They may even fix their common solution uniquely up to phase. A rule respecting the symmetries of these data cannot select a nonempty countable set of concrete proper tensor factors of the full finite-dimensional space.

For example, let a positive constraint be a sum of positive terms with common minimum zero. A state of zero energy has zero energy for each term, so each term kills that vector. Giving the individual terms as well as the sum still admits the obstruction. Their common solution and the full space play different roles. One might have physical reasons to identify all the related embeddings, or to work only on a legal subspace. The theorem concerns a specific choice of subalgebras on the full space.

## A lower bound for a single ray

Let $\psi=|i\rangle$ be a unit vector and $D_t=I+(e^{it}-1)|i\rangle\langle i|$. Every operator $X$ reducing that ray has zero matrix entries between it and its orthogonal complement. Thus $D_t X D_t^\dagger=X$. If the input includes the exact vector, replace $D_t$ by $e^{-it}D_t$ to fix the vector too. The angle parametrizes a symmetry. No time interval is used.

Use the [normalized projector and distance](PhaseGap.md) for a proposed split into dimensions $a,b\ge2$, $N=ab$. Let $p$ be the purity of the reduced state of $\psi$ on either side, and let $P(t)$ represent the factor conjugated by $D_t$. Then
$$
d(P(t),P(s))^2\ \ge\
c_i\,|e^{it}-e^{is}|^2,\qquad
c_i=\frac{2[(a-1)(b-1)+2(1-p)^2]}{N^2}\ \ge\ \frac1{2N}.
$$
The first term alone is sharp uniformly over embeddings. For a product vector take $i=(1,1)$ in an aligned product basis. For each of $2(a-1)$ local off-diagonal matrix units touching the first row or column, one of its $b$ entries gets a phase, moving its rank-one projector. Its new squared overlap is $|b-1+e^{i(t-s)}|^2/b^2$. All other projected directions are unchanged. Dividing the sum of losses by $a^2$ gives equality. Entanglement strictly raises the stated lower bound over this product case.

Every angle in a half-open interval of length $2\pi$ therefore gives a distinct laboratory. All preserve the same input data. A symmetry-respecting set containing one must contain them all.

## Derivation

In the notation of [PhaseGap](PhaseGap.md) put $W_{jk\ell h}=|P_{jk,\ell h}|^2$. Two identities make the bound uniform over all possible embeddings,
$$
\sum_{j,\ell} W_{ij i\ell}=\frac{ap}{N^2},
\qquad
\sum_{j,\ell} W_{ij\ell i}=\frac{1}{N^2}.
$$
To see this, write $R_{rs}=\sum_c\overline{U_{cri}}U_{csi}$ for the reduced matrix in bath coordinates (up to transpose). Its squared Frobenius norm equals $p=\sum_{cd}|v_{cd,ii}|^2$ by exchanging the sums. For fixed $i$ the first slice $N P_{ij,i\ell}$ is the transform of the array $\delta_{cd}R_{rs}$ by $U$ and $\bar U$ in the two free indices. The second slice $N P_{ij,\ell i}$ transforms $\bar U_{dri}\bar U_{csi}$ by $U$ and $U$. Unitarity preserves both squared norms.

Let $M$ be the sum of $W_{ij k\ell}$ with $j,k,\ell$ all different from $i$ (they can coincide with one another). All entries with first index $i$ sum to $1/N$. Subtract those with second, third or fourth index $i$. The all-equal entry was subtracted three times, so add back twice its weight. This still gives a lower bound,
$$
 M\ge\frac1N-\frac p{aN}-\frac{ap}{N^2}-\frac1{N^2}+\frac{2p^2}{N^2}
 \ge\frac{(a-1)(b-1)+2(1-p)^2}{N^2}.
$$
The last difference after multiplying by $N^2$ is $(a+b-4)(1-p)$. The other three possible positions of the unique $i$ give the same mass by adjoint symmetry and exchange of the two matrix-unit coordinates. Each such entry contributes the full squared chord times its weight. The factor $1/2$ in the distance then gives the result.

## What if the shared solution is approximate?

For a finite family $X_d$ use the square root of the sum of squared Frobenius changes as the input distance. Units and weights in this distance must be fixed before interpreting a sensitivity. Rotation of ray $i$ costs exactly
$$
 |e^{it}-1|^2 V_i \quad\text{in squared distance},\qquad
 V_i=\sum_d\sum_{j\ne i}\big(|(X_d)_{ij}|^2+|(X_d)_{ji}|^2\big).
$$
For Hermitian inputs $V_i$ is twice the sum of variances in that vector. Suppose a covariant choice gives a finite set $R$ containing $P(0)$ and is locally Lipschitz there with constant $L$. It suffices that for each small positive angle some $Q\in R$ satisfies $d(P(t),Q)^2\le L^2 V_i|e^{it}-1|^2$. Each member of $R$ distinct from $P(0)$ is separated from it by a positive distance. By continuity and finiteness all such members fail this inequality for all sufficiently small $t$. The member that works must be $P(0)$. Therefore
$$
 L^2 V_i\ \ge\ c_i,\qquad
 4 L^2\sum_d\sum_{j\ne k}|(X_d)_{jk}|^2\ \ge\ 1
$$
where the second statement uses all rays of any one basis, since $\sum_i c_i\ge1/2$. The number of laboratories drops out. In the energy basis of [the earlier result](PhaseGap.md), this implies $L\kappa\ge1/2$ even for arbitrarily long finite lists. The earlier covering result remains useful for fixed absolute error, where closeness need not improve for smaller perturbations.

## Proof boundary

[RayPurity](formal/RayPurity.lean) and [RaySlices](formal/RaySlices.lean) prove the two norm identities. [RayMass](formal/RayMass.lean) and [RaySeparation](formal/RaySeparation.lean) prove the bound for two arbitrary phases. [RayLocal](formal/RayLocal.lean), [RayFamily](formal/RayFamily.lean) and [RayOrbit](formal/RayOrbit.lean) prove the local argument, the uncountable range and the sensitivity tests for coordinate arrays. [RayCoordinates](formal/RayCoordinates.lean) connects continuous rephasings to unitary embeddings and fixes the vector representative. The reduction from Hermitian eigenvectors, variance interpretation and equality calculation for a product vector are written here. [shared_ray.py](checks/shared_ray.py) checks both slices, equality examples and noncommuting positive input families.

This test explains why simply supplying more constraints of the same kind can fail. An ordered decomposition with terms that individually change the solution is different static information. A term in such a decomposition is still a mathematical observable. Deriving a laboratory from it and establishing that a physical change takes place are separate questions.
