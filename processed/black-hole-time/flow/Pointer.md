# Make the record part of the observer

Can a stationary observer actually carry a dial without an empty memory? Yes, in the sense of **correlations between existing degrees of freedom**. The cost of physically collapsing the reading depends on what must remain accessible.

This note restricts the [joint constraint](README.md) to a memory of dimension $n$ with exactly $n$ orthogonal, readable symbols. Each projector $|k\rangle\langle k|$ has rank one. No auxiliary register stores the reported answer. The observer need not have a preferred symbol or know which symbols are adjacent. We never stipulate that a memory was clean at a different point.

Here are the sharp results for two simple dials. The columns refer to different physical requirements.

| Equal-probability geometry from the exterior | Smallest failure probability if the answer can be stored elsewhere | Failure probability for a projection onto the observer's own symbols | Memory state in the internal example |
|---|---:|---:|---|
| Equilateral triangle | $1/6$ | $1/3$ for any full-rank three-state realization | Eigenvalues $1/2,1/3,1/6$ |
| Square | $(1-1/\sqrt2)/2$ | $1/4$ for any maximally mixed four-state realization | Exactly $I/4$ |

Failure means projection outside the same allowed physical subspace. These probabilities are not rates of motion, changes in entropy, or probabilities that a particular interpretation of measurement is correct.

## 1. Conditional states and the physical meaning of projection

Write $|u_k\rangle=(|F\rangle+\zeta_k|B\rangle)/\sqrt2$ with $\zeta_k=x_k+i y_k$ on the unit circle. Take the pure balanced data case from (4)–(5) of [the main study](README.md). Only the two-dimensional logical carrier is conditionally pure. The visible state after losing access to the hole is generally mixed. Conditional purity on the carrier follows from the inferred unit radius within this model.

Assume a density operator $\rho$ supported in $P=(I-X\otimes S)/2$. It need not be pure. Purifying it mathematically gives

$$
|\Psi\rangle=\sum_k \sqrt{p_k}|u_k\rangle |k\rangle |a_k\rangle,\qquad \|a_k\|=1.
\tag{1}
$$

The auxiliary vectors describe a general mixed state and need not represent any real extra system. The form follows because a pure conditional marginal has only product extensions. In the physical state the memory blocks are

$$
\rho_{kl}=\sqrt{p_kp_l}\langle a_l|a_k\rangle |u_k\rangle\langle u_l|.
$$

The memory marginal is their trace over the carrier.

The nonselective projection onto the memory symbols removes the $k\ne l$ blocks. A selective projection keeps a particular diagonal block and normalizes. In either case, at fixed $k$ the probability of still satisfying the original constraint is

$$
s_k=\langle u_k,k|P|u_k,k\rangle=(1-x_k S_{kk})/2 .
\tag{2}
$$

The projections change no joint frequency for the symbol and an exterior test acting on the other systems. That includes all the data in (5) of the main study. Every repeatable rank-one measurement confined to the same memory, with no further action on the carrier, has these same conditional outputs. Its Kraus operators for outcome $k$ are multiples of $|k\rangle\langle k|$.

There is an additional physical check. For an output block diagonal in this pointer, the $kk$ block of the commutator with $K$ is $L p_k [X,|u_k\rangle\langle u_k|]$. The memory term makes no contribution to that diagonal block. Whenever $y_k\ne0$ the result is nonzero. Thus even weakening exact support to ordinary commutation with this same $K$ does not rescue a collapsed two-dimensional dial. This rules out a **specific simultaneous demand**. It does not force nature to use this constraint or exclude collapse laws which relax it.

## 2. Maximally mixed memory implies opposite partners

Allow arbitrary $n$ and suppose the memory marginal is $I/n$. Each weight is $1/n$. The memory off-diagonal condition requires

$$
\langle a_l|a_k\rangle\langle u_l|u_k\rangle=0 \quad(k\ne l).
$$

Two qubit rays have zero inner product precisely at opposite Bloch vectors. Consequently every nonzero off-diagonal block connects two opposite directions. The constraint gives the further operator identity

$$
S=-n\,\operatorname{tr}_{F,B}[(X\otimes I)\rho].
\tag{3}
$$

Indeed $(X\otimes I)\rho=-(I\otimes S)\rho$ on the allowed subspace. Hence $S_{kk}=-x_k$ and $S$ can couple a symbol only to symbols opposite it. If $|x_k|<1$, its unit row norm requires at least one such partner. More precisely, grouping repeated identical directions together, an opposite pair has diagonal blocks $-x I$ and $x I$ and an off-diagonal block $D$. Squaring $S$ gives $DD^\dagger=(1-x^2)I$ and $D^\dagger D=(1-x^2)I$. **The multiplicities on the two sides must agree** when $|x|<1$. Points at $x=\pm1$ are unconstrained in multiplicity.

This condition is also sufficient. To realize any collection of opposite pairs with equal multiplicities, use disjoint two-symbol blocks and the normalized pure vector on each

$$
(|u\rangle|k\rangle + |u^\perp\rangle|l\rangle)/\sqrt2 .
$$

On the two-symbol memory choose $S$ as the negative transpose of the matrix of $X$ in the displayed carrier basis. This puts the vector in (2) of the main note. Rephase the two carrier vectors if a real memory matrix is wanted. Use a singleton product state and $S=-x$ for each pole. Mix these blocks with weights equal to their dimension divided by $n$. The memory marginal is $I/n$ with no spare dimension. Its interference with the carrier resides in correlations.

Substitute (3) into (2). The exact cost of a physical pointer collapse is

$$
\boxed{1-\sum p_k s_k=\tfrac12(1-\sum p_k x_k^2).}
\tag{4}
$$

For a uniform square the second moment is $1/2$ along every diameter. The cost is always $1/4$. The same holds for all regular even polygons with at least four vertices. In particular the square is the smallest noncollinear **equally spaced regular** example with a maximally mixed memory. A regular odd polygon has no opposite pairs.

## 3. Four symbols and one packet

Let $g=4,d=3,L=5$, so $F=(4A+3C)/5$. Write $u_z=(F+zB)/\sqrt2$ for a complex number $z$ of modulus one. Give the memory four arbitrary labels $\alpha,\beta,\gamma,\delta$. Choose a real $S$ with $S\alpha=-\alpha$, $S\gamma=\gamma$, $S\beta=-\delta$, $S\delta=-\beta$. Mix the following three states with weights $1/4,1/4,1/2$:

$$
u_1|\alpha\rangle,\qquad
u_{-1}|\gamma\rangle,\qquad
(u_i|\beta\rangle+i u_{-i}|\delta\rangle)/\sqrt2 .
$$

Since $X u_z=z u_{\bar z}$, each vector satisfies the same zero constraint. The memory is exactly $I/4$. The letter order in the formula is immaterial. At **every** letter the probabilities for A, B and C are $8/25,1/2,9/50$. Counting cannot sort these letters. The joint field–absorber overlaps from (5) of the main study are

| Coincidence of symbols on the reconstructed square | Exterior overlap |
|---|---:|
| Identical | $353/625$ |
| Neighboring | $481/1250$ |
| Opposite | $128/625$ |

These three numbers determine a square without an ordering rule. Conjugating every amplitude preserves $K$, the labels, all three energy probabilities and the entire overlap table. It interchanges the two quadrature signs. A phase-sensitive experiment can compare them to a calibrated reference. Neither conjugate is selected by the real constraint or by the overlap data alone.

A nonselective projection on these memory letters, or conditioning on their outcomes, leaves the sorted data intact. A projection distinguishing C from A and B destroys the B–C coherence and makes all conditional exterior states identical. A projection distinguishing A from B and C changes none of this exterior data, since the hole already has orthogonal mass labels. These are different physical meanings of the phrase “collapse of the wavefunction.”

## 4. A sharp three-symbol cost without assuming maximal mixing

A trine is a set of three unit vectors at $120$ degrees. Take a sharp memory of exactly three symbols and equal outcome probabilities. No condition on its density matrix is made yet.

Apply (3) of the main study after resolving any auxiliary component in (1). The auxiliary measurement commutes with the constraint. Thus, as an operator on the purifying space,

$$
\sum_{k=0}^2 y_k |a_k\rangle\langle a_k|=0 .
\tag{5}
$$

Here the $y_k$ sum to zero, and at least one is nonzero. One sign appears exactly once, ignoring zeros. The rank-one projector on that side must equal a convex combination of those on the opposite side. Taking its expectation on its own unit vector proves every positive-weight projector is the same. Thus all nonzero-$y$ letters have collinear auxiliary vectors.

Two trine states have absolute overlap $1/2$. The corresponding off-diagonal memory entry therefore has magnitude $1/6$. The memory's trace distance from $I/3$ is at least $1/6$, by testing the equal superposition of these two symbols with the phase aligned to that entry. **There is a measurable minimum departure from maximal mixing.** A fully mixed three-state register is impossible.

If none of the three $y$ values is zero, all auxiliary vectors are collinear. The entire state on carrier and memory is pure and the memory has rank at most two. Therefore **full memory rank forces one pole**. The other two points then have $x=\mp1/2$ and opposite $y$ values. The auxiliary vector at the pole must be independent of the common vector at the other two symbols. Taking linear functionals on the auxiliary space isolates a pole product vector and a two-symbol vector, each separately in the zero space. The pole thus has $S_{00}=-x_0$. In the pair the two carrier states have the same magnitude in each $X$ eigencomponent and opposite relative signs, up to individual phases. Their two memory components in the $X$ basis are equal-weight sum and difference vectors with opposite $S$ signs. Hence $S_{11}=S_{22}=0$. Equation (2) gives survival $1,1/2,1/2$, proving the stated exact **$1/3$ leakage**.

**Attainment.** Use $\zeta=(-1+i\sqrt3)/2$. Take the mixture with weight $1/3$ on $u_1|0\rangle$ and $2/3$ on $(u_\zeta|1\rangle+\zeta u_{\bar\zeta}|2\rangle)/\sqrt2$. Let $S$ negate the pole and swap the other two with minus signs. The memory eigenvalues are $1/3,1/2,1/6$. Every eigenvalue is positive. The distance to $I/3$ is exactly $1/6$. No fresh memory is stipulated.

## 5. Can a second, untouched register already know the answer?

This is a diagnostic extension, not an extra observer in the base universe. Suppose some further system, untouched by $K$, guesses the memory symbol with error $e$. For any joint distribution of a guess $j$ and true outcome $k$, the conditional purity of $u_k$ means that conditioning further on $j$ cannot alter that ray. Equation (3) in the main study therefore gives $\sum_k p(k,j)y_k=0$ for each $j$. The correct guesses at $j$ have to be balanced by mistakes at $j$. Summing and using $|y_k|\le1$ yields

$$
\sum_k p_k |y_k|\le 2 e .
$$

A perfect untouched copy excludes all nonzero transverse signs. For the displayed square the lower bound is $1/4$. It is attained by storing which of the three mixture blocks is occupied, since the two signs within the pair are equally likely. For the displayed trine the two nonpole outcomes have exactly opposite $y$. They must have equal weights at every guess, so the exact minimum error is $1/3$, attained by knowing whether the pole is occupied. This is a bound on **preexisting accessibility**. It assumes no operation that writes a copy in a designated past.

## 6. What this does and does not explain

A rank-one pointer can encode a cyclic geometry without a clean memory. Choosing the correlations in (1) supplies structure. A fully mixed marginal can hide that structure. The matched operator $S$, the physical meaning of its pointer and the allowed eigenspace remain inputs. In particular this model does not derive either an observer's ability to manipulate B and C jointly or the selection of an individual outcome.

[Pointer.lean](Pointer.lean) checks the unique-sign argument after taking the scalar expectation, the magnitude bound, row-norm implication, internal cost identities and overlap formula. [Station.lean](Station.lean) checks the compensation bound for a selected subensemble. [check.py](check.py) constructs the entire $9$- and $12$-dimensional density matrices using rational complex arithmetic in the relevant quadratic fields. It verifies the stationary constraints, dephasing costs, Gram recovery and permutation counts. The Hilbert space classifications and extension arguments are written proofs.
