# Exact ladder equations under an occupation cutoff

Fix the active wave sites S. In the countable Fock space let H be `Quadratic.core s c S N t`, let C be `creation (.inr (i,b)) N 0`, and let D be its adjoint `annihilation (.inr (i,b)) N`. Write C′ and D′ for the opposite sign. For i in S and any vector x with total particle number at most n, the verified identities are

$$
[H,D]x=-(A_iD+B_iC')x \quad(n+2\le N),\qquad
[H,C]x=(A_iC+B_iD')x \quad(n+3\le N).
$$

Here the coefficients are the real functions `Pair.A` and `Pair.B` evaluated at `Pair.gain s c i` and time t. The sign convention is $[R,T]=RT-TR$. The number term includes the anti-Wick identity shift. Its commutator has the usual unit coefficient on the interior sectors.

The proof uses the coefficient formulas for the square-root occupation ladders. Adjoints remove a particle. Equal-cutoff creators commute, as do their adjoints. The mixed commutation identity is needed only on sectors with room for the indicated operations. The extra cutoff on the two-particle link can then be dropped for the interior calculation. No assumption of finite momentum support is used.

The bounded operator `Quadratic.defect` is $[H,D]+A_iD+B_iC'$. It and its adjoint annihilate all inputs with $n+4\le N$. For every fixed compact time window, `defect_bound` controls its norm uniformly over the active sites, both signs and all N by $C(N+1)\sqrt{N+1}$. The adjoint has the same bound by isometry. Theorem `defect_pair_bound` therefore gives the weak bound
$$
|\langle x,\mathrm{defect}\ y\rangle|
\le C(N+1)\sqrt{N+1}\,\|x-x_0\|\,\|y-y_0\|
$$
for arbitrary low-sector approximants $x_0,y_0$ with $n+4\le N$. This identifies the two tails requiring control in a cutoff limit. It makes no small-error claim on arbitrary vectors of high occupation. A single traveling ladder changes momentum, so the identities live on the ambient Fock space.
