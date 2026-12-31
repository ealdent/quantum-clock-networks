# What a finite sign vote cannot implement

`Vote.effect K n` is the existing physical binomial POVM summed over outcomes with `Sample.raw n k ≥ 0`. Ties count as first-branch readings. This is a finite-outcome measurement on one state. The integer \(n\) labels the POVM, with no independence assumption about repeated copies.

For a self-adjoint contraction \(K\) and **every** \(n\ge1\), `Vote.projection_iff` proves
\[
   F_n\text{ is an orthogonal projection}\quad\Longleftrightarrow\quad K^2=I.
\]
The finite vote always commutes with `Sharp.cut K`. Commutation alone therefore does not make the vote sharp.

The scalar response \(f_n(x)\) is the probability that a binomial count with success parameter \((1+x)/2\) is at least \(n/2\). At every interior \(x\) both extreme counts have positive probability and give opposite decisions. At the two endpoints the decision is deterministic. The real continuous functional calculus gives \(F_n=f_n(K)\) and hence the equivalence above. The proof requires no particular clipping model.

If there are unit vectors with \(\|Kx\|\) arbitrarily small, zero lies in the spectrum even if it is not an eigenvalue. Pairing counts \(k\) and \(n-k\) gives \(2f_n(0)=1+\Pr(\mathrm{tie})\). The largest fair binomial atom is at most \(1/2\) for positive \(n\), and odd counts do not tie. Thus `Vote.defect` and `Vote.defect_odd` give
\[
   3/16\le\|F_n-F_n^2\|\le1/4,\qquad
   \|F_n-F_n^2\|=1/4\quad(n\text{ odd}).
\]
The lower bound uses zero in the spectrum and cannot hold for all meters, since the identity meter gives zero defect. The actual meter needs a separate argument establishing the spectral hypothesis.

`SliceBranchVoteDistance` proves a stronger obstruction. Every orthogonal projection \(P\), even one depending on \(n\) or failing to commute with \(K\), satisfies
\[
   \|F_n-P\|\ge1/4,\qquad \|F_n-P\|\ge1/2\quad(n\text{ odd}).
\]
Indeed \(\frac12 I-P\) is invertible with inverse norm 2. A smaller perturbation than \(1/2\) stays invertible, while \(f_n(0)I-F_n\) is singular by spectral mapping. This excludes operator-norm approximation to the sharp cut. Uniformly small errors on the two selected families of localized packets remain compatible with these worst-case bounds.
