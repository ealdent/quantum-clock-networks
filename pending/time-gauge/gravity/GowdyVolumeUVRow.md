# Recovering evolution from the instantaneous oscillator equations

Work in the [regular frame](GowdyVolumeUVFrame.md) of the polarized circle model. Keep the signed momentum integral, equal opposite occupations at every frequency, the same vacuum subtraction and an affine origin of slope $s$. There are no frequency or occupation cutoffs in the statements. The homogeneous polarization mode is still omitted here.

## Specify a Hamiltonian without the propagator

For $k\ne0$, frequency $\nu=n+1$, $w=8\pi\nu/k$ and $g=e^{-b}/w$, take the tridiagonal expression
$$
 (h_n x)_j=(we^b+g/2)j x_j+
 \frac g4\big[j x_{j-1}+(j+1)x_{j+1}\big].
$$
The lower entry vanishes at $j=0$. On words $F$ of normalized squeezed rays with only finitely many nonvacuum factors prescribe
$$
 H_{s,k,b} F=-sk F+\lim_{N\to\infty}
 \sum_{n<N} F[n\leftarrow h_n F_n].
$$
The replacement is in one factor. Every untouched vacuum contributes a possible excitation, so even a finite word generally has an infinite sum. The sign follows from `smoothRow` encoding $-ih_n$.

[Take the closed linear span of these graph pairs](GowdyVolumeUVRowBase.lean) at each momentum. Existence of the sum on the words for $k\ne0$ follows from `row_launch`. [Symmetry](GowdyVolumeUVRowSymmetry.lean) passes from finite sums to the closure. The [direct graph](GowdyVolumeUVRowDirect.lean) consists of pairs of square-integrable sections satisfying these fibre conditions almost everywhere. This ignores any choice of a value at $k=0$.

## Check that the prescribed graph actually drives the states

The evolved product generally has infinitely many changed factors. [Approximate in both graph components](GowdyVolumeUVCloseRow.lean), retaining the vacuum velocity beyond the cutoff from the untouched part of the word. [Apply the result to the moving product](GowdyVolumeUVRowEvolve.lean) and lift it to localized momentum packets. This gives a [dense space of initial data](GowdyVolumeUVRowDomain.lean) whose trajectories satisfy the graph equation for all $b$. Evolution takes this space onto its counterpart at every other reading. It also gives density of the operator domain. Symmetry and density guarantee single-valuedness.

[`rowHamiltonian`](GowdyVolumeUVRowHamiltonian.lean) is closed, densely defined and symmetric. Strong solutions obey $iX'=H_{s,b}X$ and agree with the constructed evolution. To include arbitrary data, use continuous $Y$ and all [test curves](GowdyHistoryTest.lean) $x$ differentiable in norm with $x(b)$ in the prescribed domain and $z=x'+iH_{s,b}x$ continuous. Require
$$
 \frac{d}{db}\langle x(b),Y(b)\rangle=\langle z(b),Y(b)\rangle .
$$
[`row_weak_iff`](GowdyVolumeUVRowHamiltonian.lean) says this is equivalent to being the orbit of $Y(a)$, at any choice of $a$. Sufficiency follows by taking the dense strong family as tests with $z=0$. Necessity uses [passage to the limit in the scalar test equation](GowdyHistoryTestPass.lean). The definition of this test class uses only the graphs. It does allow time-dependent tests.

## What a volume threshold can tell us

Fix $B<A<C$, any threshold $c$, any $s$ and any momentum band $[l,u]$ with $l<u$. [`strong_triple`](GowdyVolumeUVRowTriple.lean) gives one normalized strong solution, confined to this band at every reading. Write $p(b)$ for its probability of geometric mean log volume at most $c$, with the detector transformed with the state. Then $p(B)>p(A)>p(C)$, while for some $B<t<A<r<C$ one has $p(t)<p(A)<p(r)$. In particular **the same probability occurs at three distinct readings**, one strictly before $A$, one at $A$ and one strictly after it.

The [strict inequalities survive approximation](GowdyVolumeUVTripleRegBase.lean) by data in the dense strong family after restriction to the chosen band and normalization. Continuity gives the exact equalities anew. This avoids differentiating a threshold projection. The state can depend on the requested readings, slope, threshold and band. The result gives neither a uniform energy budget nor an equality of entire volume distributions.
