# When do the individual switches commute?

This is a separate test from the ordered one in [the main note](README.md). Two laboratories each have a bit that can be changed. A flip of either bit has to fix **the other lab's report**, including its microscopic value, even if the external data show no statistical change. Each switch separately exists under the assumptions below. Asking whether they commute can detect a further obstruction. No order between the two sites is assumed.

## A sharp cost for coherent switches

Give each of the four setting combinations a Hilbert space of dimension $N$ with the normalized identity as its state. In each block take two commuting signs for the reports. Suppose the marginal of each sign is unchanged when just the *other* setting changes. These are the only data assumptions. They imply equal dimensions of each protected eigenspace on neighboring blocks. Thus each switch separately admits unitary identifications along its two edges, pairing the opposite direction with the adjoint. The resulting global Hermitian involutions $F,G$ preserve the uniform state. The allowed identifications are arbitrary, including coherent rotations inside eigenspaces.

Write $E_{xy}$ for the mean of the product of the two reports in setting $xy$. Define

$$
 S=\max_{\prod_{xy} t_{xy}=-1}\sum_{xy}t_{xy}E_{xy},
 \qquad
 \kappa=\max(0,S/2-1).
$$

The $t_{xy}$ are signs. The first number uses the Clauser–Horne–Shimony–Holt inequalities. For a fixed choice of report projectors on these four blocks, the following are separate minima over all protecting switches.

$$
\begin{aligned}
\min \frac{\|FG-GF\|_{\rm HS}^2}{2(4N)}&=\kappa,\\
\min \frac{\operatorname{rank}(FG-GF)}{4N}&=\kappa/2,\\
\min \|FG-GF\|_{\rm op}&=
  \begin{cases}
   0 & \kappa=0,\\
   \sqrt2 & \kappa>0 .
  \end{cases}
\end{aligned}
$$

Here the squared Hilbert–Schmidt norm is the sum of squared absolute matrix entries and the operator norm is the largest singular value. Vanishing of all three costs is equivalent to the existence of a commuting pair. The operator norm exposes a worst-case obstruction even if only a small fraction of the state is affected.

## Why coherence cannot lower the costs

Pass around the square of settings using the protecting identifications. This is an algebraic comparison of the two ways to identify settings, without postulating a physical sequence. Write $W$ for the product returning to the starting block. On each block the difference $FG-GF$ is unitarily equivalent by left and right multiplications to $I-W$ or its adjoint. The four return maps differ by conjugation or reversal. Hence all three costs reduce to the corresponding ones for $I-W$ on $N$ dimensions.

Pull the reports back to the starting block by these identifications. The signs can be denoted $X_0,X_1,X_2,X_3,X_4$, where the two signs in each block are an adjacent pair in this list. The repeated sign at each edge exists because that sign is protected. The last sign is $W^*X_0W$. Pick a maximizing set of signs $t_j$. Let $\ell_j$ be the fraction of the $j$th block violating $X_j=t_j X_{j+1}$. Adjacent signs commute, so the rank of $X_j-t_j X_{j+1}$ is exactly $N\ell_j$. A signed telescoping sum, using $\prod_j t_j=-1$, gives

$$
 \operatorname{rank}(X_0+W^*X_0W)\le N\sum_j\ell_j,\qquad
  \kappa=\max(0,1-\sum_j\ell_j).
$$

Its kernel has dimension at least $N\kappa$ and is invariant under $X_0$. Indeed on a kernel vector the two involutions have opposite values as vectors, so applying either one keeps it in the kernel. Choose there an eigenbasis of $X_0$. Every basis vector $v$ is taken by $W$ into the opposite eigenspace, giving $\|(I-W)v\|^2=2$. This proves the lower bounds on both norms. Also $X_0-W^*X_0W$ is injective on that kernel and has rank at most $2\operatorname{rank}(I-W)$ by expanding its difference into two terms. This gives the rank bound.

The first bound has a version for approximate protection. At each identification let $e_j$ be the trace norm of the difference between the matched signs, divided by $2N$. Inserting these differences into the telescope gives $\|X_0+W^*X_0W\|_1/(2N)\le \sum_j(\ell_j+e_j)$. Since $2\operatorname{tr} W=\operatorname{tr}(W(X_0+W^*X_0W)X_0)$, the normalized squared Hilbert–Schmidt cost is at least $\kappa-\sum_j e_j$.

## Integer construction at the original dimension

Choose a joint eigenbasis in each block. Regard every basis vector as an edge with two sign labels, running from the corresponding sign of one report to the corresponding sign of the next report. There are four layers of signs around the square. Equal protected marginals mean the number of incoming and outgoing edges agrees at every vertex. A pairing of these edges is precisely a choice of basis permutations for the protecting maps.

Peel off simple directed cycles until no edge remains. Each cycle makes one or two complete circuits because there are only two vertices at a layer. A single circuit is an ordinary assignment with one sign chosen at every layer. A double circuit uses each sign once at each layer. Its four transitions are bijections described by signs $t_j$ with product $-1$. Call this a twisted pair. The following two reductions lower the number of twisted pairs without changing any given table count.

- Two different twisted patterns can be replaced by four ordinary assignments. Swap a whole transition between them at one layer where they differ. The product of each pattern becomes $+1$, so each now splits into two ordinary assignments.
- Suppose a twisted pattern and an ordinary assignment coexist and the assignment violates at least three of its transitions. Rename signs so the assignment uses zero everywhere. At a matching layer the three available edges are $00,00,11$. At a violating layer they are $00,01,10$. To make three ordinary assignments, choose one of the three to carry the single 1 at each vertex layer. Keep that choice across matching layers and change it across violating layers. This is possible around the circle by alternating two choices, using a third to close an odd cycle of three or more changes. The three assignments then use exactly the available edges.

When the reductions stop, either every circuit closes singly or all remaining twisted pairs use the same pattern and every ordinary assignment violates exactly one transition of it. In the latter case, if $b$ pairs remain, the total fraction of violations for that pattern is $(N-2b)/N$. Hence $\kappa\ge 2b/N$. The return permutation fixes the ordinary assignments and exchanges the two elements of each twisted pair. Its normalized squared Hilbert–Schmidt cost is $2b/N$ and normalized rank is $b/N$. The lower bounds show both attain equality. For the operator norm attach one minus sign per twisted pair to one of the edge identifications, with the inverse phase on the reverse edge. The new return acts on each affected pair as a quarter turn. Its two eigenvalues are $\pm\mathrm i$ and the cost is $\sqrt2$. This choice need not also minimize rank.

The same proof applies to a cycle of $m\ge3$ binary pair tables with matching one-variable margins, replacing $\kappa$ by $\max(0,(S-m+2)/2)$ and testing the return unitary directly. [check_cycles.py](check_cycles.py) compares every balanced small integer table against an independent search over sums of single and double circuits. It verifies 10,082 tables including 4,009 squares. Run it with Python 3.10 or later and assertions enabled. The operator proof is analytic.

## Limits and prior work

The zero-cost probability condition for the square is [Fine's theorem](https://arxiv.org/abs/1403.7136). The violation measure has an established interpretation in [work on the contextual fraction](https://arxiv.org/abs/1705.07918), and a [geometric account of contextuality](https://arxiv.org/abs/2202.08719) discusses comparison around closed paths. The calculations above specialize to explicit coherent identifications, three operator costs and integral attainment without enlarging the uniform blocks. No priority claim is made.

The uniform state within each block is essential. A general entangled pure state with two report bases per party can violate these inequalities even when the setting flips simply act on separate setting registers. The normalized trace would then fail to equal the observed statistics. These bounds do not preclude quantum measurements of that kind. A failed commuting-switch test is evidence against a particular kind of simultaneous record-preserving identification. It does not supply a time direction.
