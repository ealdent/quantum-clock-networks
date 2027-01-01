# Can a stationary state pick its own laboratory?

[Study 26](README.md) · [Sources and assumptions](StaticSources.md) · [Near stationarity](PhaseGap.md) · [A program inside a fixed law](Records.md)

**With only a finite-dimensional Hilbert space, one Hermitian constraint $H$ and one stationary density matrix $\rho$, no basis-independent rule can pick even a finite nonempty list of proper quantum tensor factors.** This includes an unordered list in which the factors can be exchanged. The same data can specify some transformations. Every member of a finite list of reversibles selected in this way leaves $\rho$ fixed. Nonunitary branches have more freedom.

These results address the specific starting point $[H,\rho]=0$. They require neither a flow $e^{-itH}$ nor any other comparison of dates. They leave room for a more structured law, a choice up to symmetry, an infinite family of possible observers or a new physical principle governing what happens.

## What counts as a derivation?

A rule based only on the stated data must give the same answer when everything is expressed in different coordinates. In particular, a unitary preserving the data acts on the answer by a symmetry of the answer. For a list of settings or laboratories we allow a permutation of the list. Such covariance is a **necessary** test. It cannot distinguish a physically correct rule from an arbitrary covariant prescription.

The answer sought here is concrete. A laboratory is a specified subalgebra of the operators on this very space. An abstract pair of dimensions, or all embeddings identified modulo the symmetries of the starting data, is a different output. If all symmetry-related embeddings are physically equivalent, the obstruction concerns picking a representative. It does not by itself prohibit invariant **relations** among people, settings and records.

Diagonalize $H$ and $\rho$ together. Any independent choices of phases $D_\theta|i\rangle=e^{i\theta_i}|i\rangle$ preserve both. This remains true when some eigenvalues coincide. A stationary pure state is a ray. If a particular vector in that ray is supplied, a common phase of $D_\theta$ can always be removed to fix it exactly, with no change to conjugation of operators. These phases are coordinate freedoms. None represents elapsed time.

## Why a proper tensor factor fails

A finite quantum subsystem with no classical center has an algebra $B$ of observables closed under linear combinations, products and adjoints, containing identity, whose center consists of scalars. A concrete tensor factor is of the form $M_a(\mathbb C)\otimes I_b$ in some basis. A proper nontrivial factor has $a,b\ge2$.

1. Each laboratory in a finite invariant list must be preserved individually by all coordinate phases. Indeed take an $m!$th root of a phase acting on one coordinate, for a list of length $m$. This root is itself a symmetry, and repeating its permutation $m!$ times returns each member. This is a group identity, with no physical repetition assumed.
2. If $X\in B$ has $X_{ij}\ne0$ for $i\ne j$, then $B$ contains the matrix unit $E_{ij}$. To see this, let $T_i(u)$ denote conjugation by the phase $e^{iu}$ at coordinate $i$. Form
   $$
   Y=X-T_i(\pi)X,\qquad Z=(Y-iT_i(\pi/2)Y)/4 .
   $$
   Here the italic $i$ multiplying $T_i$ denotes the imaginary unit. $Z$ keeps precisely the off-diagonal part of row $i$. Then $Z-T_j(\pi)Z=2X_{ij}E_{ij}$. Only subalgebra membership and linear combination were used.
3. Products and adjoints give $E_{ii}$ and $E_{ji}$. Take all $k$ with $E_{ik}\in B$. The sum of their coordinate projections belongs to $B$ and commutes with it. Otherwise an off-diagonal matrix entry across the cut would give a further matrix unit by step 2. This nonzero central projection must be identity. Thus all $E_{ik}$, and by multiplication all matrix units, belong to $B$. The alternative is that every member of $B$ was diagonal, making $B$ equal to its center.

Hence each such algebra is scalar or the whole algebra. A nontrivial decomposition into a finite set of tensor factors cannot be selected either. Even a continuum of possible unitary operations **within** each of the proposed labs does not remove this obstruction.

This is related to the symmetry obstruction in [Stoica](https://arxiv.org/abs/2401.01793) and [Soulas, Franzmann and Di Biagio, Lemma 2.9](https://arxiv.org/pdf/2512.07468v2#page=5). Their later positive construction uses a simple spectrum and a pure vector with support on **every** eigenvector, so that polynomials in $H$ applied to that vector span the space. For a stationary pure state these polynomials span a line. [See their Eq. (18) and hypotheses](https://arxiv.org/pdf/2512.07468v2#page=12). Identifying a class of local laws from spectral information also has different equivalences, as discussed in [the comparison of approaches](StaticSources.md).

## Which operations survive?

Ignore locality entirely. Describe an operation with a specified outcome by a completely positive map from the whole matrix space to itself, with unnormalized output. For each branch $s$ write
$$
\Phi_s(X)_{ac}=\sum_{bd}K^s_{ab,cd} X_{bd},\qquad
K^s_{ab,cd}=\sum_\ell A^s_{\ell,ab}\overline{A^s_{\ell,cd}} .
$$
The $A_\ell$ are Kraus matrices. The coefficients describe the branch without selecting an implementation. Conjugating the input coordinates and output coordinates multiplies this coefficient by
$$
\exp\big[i(\theta_a-\theta_b-\theta_c+\theta_d)\big].
$$
Unless $a=b,c=d$ or $a=c,b=d$, the exponent can run through all real values times $i$. No finite list of values contains the resulting circle for a nonzero coefficient. Thus a finite list closed under conjugation, even allowing relabelings, obeys
$$
\Phi_s(X)_{aa}=\sum_b T^s_{ab}X_{bb},
\qquad
\Phi_s(X)_{ac}=L^s_{ac} X_{ac}\quad(a\ne c).
$$
Here $T^s_{ab}=K^s_{ab,ab}\ge0$, $L^s_{ac}=K^s_{aa,cc}$. The columns of $\sum_s T^s$ sum to one for a complete instrument. Positivity of the remaining block with diagonal $T^s_{aa}$ and off-diagonal $L^s_{ac}$ is the other complete-positivity condition. This is the diagonal-unitary covariance structure studied by [Singh and Nechita, Theorem 6.4 and Eqs. (33)–(39)](https://arxiv.org/pdf/2010.07898#page=29). The argument here derives individual covariance from finite setwise closure.

* A single Kraus matrix is diagonal or has just one off-diagonal entry and no other entries. Indeed a nonzero off-diagonal entry cannot have nonzero product with the conjugate of any different entry. A unitary must therefore be diagonal. Even when only its channel is chosen, so its phase is free, it fixes every diagonal state.
* Outcomes, their probabilities and conditional states on the stationary input reduce to ordinary nonnegative weights on the common eigenbasis. The rule allows a jump $|a\rangle\langle b|$ and can change the populations. Such a branch need not conserve energy or preserve the physical sector. A zero-energy subspace of higher dimension also has more symmetries, which can further restrict the choice.
* Even exact preservation of the stationary state **on average** leaves two radically different options, identity and $X\mapsto\operatorname{Tr}(X)\rho$. Both are canonical, trace preserving, and fix $\rho$. The second erases all input information. In the special case $H=0,\ \rho=I/n$ both even preserve all the constraint data on every state. Neither a mathematical definition nor stationarity supplies a physical device that implements one.

There is also a quantitative test. Suppose each transformed coefficient lies within $\epsilon$ of some entry at that same location in an $m$-member list. No consistency of the approximating choices is needed. Each coefficient forbidden above has modulus at most $m\epsilon$. Take $m+1$ points on its circle with equally spaced projections on a diameter. Two points must be covered by one disk of diameter $2\epsilon$. For an $N$-dimensional unitary, this gives $|U_{ab}|^2\le N m^2\epsilon^2$ off diagonal by testing its products with all entries of row $b$.

## Proof boundary

[StaticPhase](formal/StaticPhase.lean) proves the covering bound. [StaticMenu](formal/StaticMenu.lean) proves the exact equivalence, diagonal and off-diagonal rules. [StaticBranch](formal/StaticBranch.lean) verifies conjugation of Kraus coefficients, the single-matrix alternative, the approximate bound and invariance of diagonal inputs under the reversible choice. [StaticFactor](formal/StaticFactor.lean) proves the matrix-unit and center argument, including a variant assuming equivariant linear projections onto the candidate algebras. [StaticLab](formal/StaticLab.lean) proves the direct result from setwise covariance, without requiring such projections. The simultaneous eigenbasis, relation between Kraus maps and operations, and meaning of a physical factor are the written reductions. [static_choice.py](checks/static_choice.py) checks the phase averages, extraction and controls. These are model calculations.
