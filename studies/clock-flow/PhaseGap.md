# Can a nearly stationary state select a stable laboratory?

[Study 26](README.md) · [The exact symmetry](StaticChoice.md) · [One shared eigenvector](OneRay.md) · [Sources](StaticSources.md)

**A tiny violation of stationarity can distinguish laboratories in principle. It cannot pick a short list stably, in the sense below.** At fixed accuracy better than $1/2$ in a normalized distance, covering the possible orientations of even one laboratory costs exponentially many choices in the dimension of the Hilbert space.

## What changes physically?

Keep a Hermitian $H$ fixed on $\mathbb C^N$. Use a basis diagonalizing $H$ and each diagonal block of a density matrix $\rho$ within degenerate energies. Let $\kappa$ be the Frobenius norm of its off-diagonal part. For every independent change of phase $D$ of the energy coordinates,
$$
\|D\rho D^\dagger-\rho\|_F\le 2\kappa,\qquad
g\kappa\le\|[H,\rho]\|_F
$$
if every nonzero off-diagonal entry connects energies at least $g>0$ apart. Both inequalities follow entry by entry. Control by a commutator alone can be poor when energy gaps are small.

A possible laboratory is a concrete algebra $M_a\otimes I_b$ in any unitary coordinates, $a,b\ge2$, $ab=N$. Represent it by the orthogonal projector in Hilbert–Schmidt space **divided by $a$**, so its matrix $P$ has Frobenius norm one. Use $d(P,Q)=\|P-Q\|_F/\sqrt{2}$. The score $1-d^2$ is the real inner product of these unit matrices. This measures the location of the observable algebra, independent of which local basis represents it. It averages over operator directions and need not equal an experimental resolution.

Consider a prescription respecting changes of coordinates and giving a nonempty list of $m$ such algebras. Assume only that on replacing $\rho$ by $D\rho D^\dagger$, each returned algebra lies within $L\|D\rho D^\dagger-\rho\|_F$ of some member of the original list. No matching of labels is needed. Then
$$
\boxed{1\le 8m L\kappa},\qquad
\boxed{m\ge \exp\!\left[\frac N{64}
\left(\frac14-4L^2\kappa^2\right)^2\right]}
\quad\text{for the second bound when }2L\kappa\le\tfrac12 .
$$
The [local argument for a single ray](OneRay.md) improves this to $1\le 2L\kappa$ for every finite list when the input error controls the output even at infinitesimal angles. At exact stationarity there is no such finite rule. For one laboratory the first bound improves to $1\le 4 L\kappa$. The cost concerns a concrete choice. A whole equivalence class presented without representatives evades this test.

## Why a phase matters so much

For any one member $P$ the list has to cover the whole orbit $P^z$ of independently rephasing the basis vectors, within $\epsilon=2L\kappa$. The following argument also applies to arbitrary covers, with $\epsilon$ independent of a state or rule.

Write $U_{cki}=\langle c,k|i\rangle$ for the unitary between the two descriptions. In matrix-unit coordinates $u=(i,j)$ on operator space, use
$$
v_{cd,u}=\sum_k\overline{U_{cki}}U_{dkj},\quad
P_{uv}=\frac1N\sum_{cd}v_{cd,u}\overline{v_{cd,v}},\quad
P^z_{ij,kl}=z_i\bar z_j\bar z_k z_l P_{ij,kl}.
$$
The $v_{cd}$ represent the local matrix units, hence are orthogonal with squared norm $b$. Put $s_u=\sum_{cd}|v_{cd,u}|^2$. Cauchy–Schwarz gives $s_u\le1$. Summing over either $i$ or $j$ gives $a$ by unitarity. It follows that
$$
 w_u=\sum_v |P_{uv}|^2=\frac{s_u}{aN},\qquad
 |P_{uu}|^2=\frac{s_u^2}{N^2}\le\frac{w_u}{b},\qquad
 \sum_j w_{ij}=\sum_j w_{ji}=\frac1N.
$$

Choose each $z_i$ independently from $1,-1,i,-i$. Only entries $u=v$ or $u=(i,i), v=(j,j)$ survive averaging. Indeed each exponent is between $-2$ and $2$, and a nonzero exponent has zero mean. The surviving squared mass is bounded above by
$$
 \sum_i w_{ii}+\frac{1-\sum_i w_{ii}}{b}
 \le\frac1a+\frac1b-\frac1N\le\frac34.
$$
An aligned product basis attains the dimension-dependent bound. The mean score against **any** other proper factor $Q$ is at most $3/4$, by averaging its and $P$'s surviving squared masses. This permits different factor dimensions among the candidates.

In particular some orbit point is at distance at least $1/2$ from $P$. Moving continuously in the phase angles reaches all intermediate distances. This is a connected set of possible descriptions, with no speed or temporal evolution. Each radius-$\epsilon$ ball covers a range of distances of length at most $2\epsilon$, by the triangle inequality. Thus $4m\epsilon\ge1$. When the only center is $P$, the full $1/2$ must fit.

## Why many choices are needed

Use two independent bits per index to generate the four phases. Changing one bit only affects matrix entries containing that index in one of four slots. Their squared mass is at most $4/N$ for each of $P,Q$. Thus the score $F$ changes by at most $8/N$ per bit. Averaging over a bit with possible values $r,s$ of $F$ uses
$$
 \frac{e^{tr}+e^{ts}}{2}
 =e^{t(r+s)/2}\cosh(t(r-s)/2)
 \le e^{t(r+s)/2+t^2(r-s)^2/8}.
$$
The remaining averaged function retains the same bounds on changes. Applying this to all $2N$ bits gives $\mathbb E e^{tF}\le e^{3t/4+16t^2/N}$ for $t\ge0$. A cover must have some score at least $1-\epsilon^2$ for each setting of the bits. Sum the exponentials over the $m$ choices and use $t=N(1/4-\epsilon^2)/32$ when $0\le\epsilon\le1/2$. This gives
$$
 m\ge \exp[N(1/4-\epsilon^2)^2/64].
$$
The constant is conservative. The exponential order in $N$ for fixed $0<\epsilon<1/2$ is necessary and sufficient for a cover of this orbit. Indeed fix one phase by the common phase freedom, round each remaining angle to the nearest of $k$ equally spaced angles and take the resulting $k^{N-1}$ centers. Each entry's phase multiplier changes by at most $4\pi/k$, so $d\le2\sqrt2\pi/k$. Taking $k=\lceil 2\sqrt2\pi/\epsilon\rceil$ suffices. This construction chooses a starting lab and coordinates. It does not derive them.

## Verification boundary

* [PhaseFrame](formal/PhaseFrame.lean), [PhaseLab](formal/PhaseLab.lean) and [PhaseBudget](formal/PhaseBudget.lean) derive the entry bounds and the uniform $3/4$ estimate from the unitary entries.
* [PhaseCharacter](formal/PhaseCharacter.lean), [PhaseCube](formal/PhaseCube.lean), [PhaseCover](formal/PhaseCover.lean) and [PhaseEntropy](formal/PhaseEntropy.lean) prove cancellation and the exponential covering inequality by finite sums.
* [PhaseMetric](formal/PhaseMetric.lean), [PhasePath](formal/PhasePath.lean) and [PhaseStability](formal/PhaseStability.lean) prove the distance identities, a continuous range of distances, the four-phase change of basis, the state estimates and both stability bounds from the orbit cover hypotheses.
* The reduction of equivariance to a cover, the sharper dimension-dependent average and the grid upper bound above are written arguments. [phase_labs.py](checks/phase_labs.py) checks unitary changes of coordinates, examples attaining the average and comparisons with exhaustive sums.
