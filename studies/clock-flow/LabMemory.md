# Can this universe keep a record?

[Study 26](README.md) · [Lifetime access](Tube.md) · [Record costs](Messages.md) · [A small reader](Broadcast.md)

The original [record problem](Records.md) asks for more than agreement between labels. A choice must be implementable, its effects must persist, and another system must be able to read them. Here is one answer with the resources stated explicitly.

**In the flat two-clock model, bounded rooms arbitrarily far in the future can implement an indefinitely growing register with uniformly small total error and uniformly bounded field energy at the ends of the operations. The rooms may need to grow without bound.** Initial data, finite choices, and the rule for composing local operations are supplied. The theorem gives access to the memory. It does not create those choices from the vacuum.

## Precise statement

Use the vacuum Hilbert space $\mathcal H$ and $H=P+Q$. Choose any $\Lambda$ for which there is nonvacuum spectrum strictly below $\Lambda$. The band $\Pi=1_{[0,\Lambda]}(H)$ has infinite rank. Indeed a nonzero spectral point below the cutoff with positive null coordinates has an entire boost arc there, with infinitely many disjoint spectral neighborhoods. The vacuum belongs to this band.

* Put a countable orthonormal register in the band, including the vacuum as the blank. At each step allow finitely many settings. Each ideal gate is a unitary on a finite-dimensional part of the register, extended by identity. More generally take a finite instrument, with Kraus operators on this part, extended with one idle outcome equal to the identity on its complement and the others zero there. We can refine outcomes to use one operator per outcome. Pad to a common finite output alphabet, or implement larger finite readouts by binary trees.
* Start on a prescribed finite list of normalized band vectors. For any $\epsilon>0$ there exists **one schedule**, with all its menus chosen in advance, consisting of bounded diamonds. The first can be after any requested event. Each lies strictly to the chronological future of the entire preceding diamond. The physical instruments have their Kraus operators inside the corresponding diamond algebra. Settings may depend on all earlier outcomes.
* At every finite cut, for **every** such policy, the total variation distance between the entire actual and ideal transcript laws is less than $\epsilon$. For an ideal branch vector $\xi_j$ and its actual counterpart $\eta_j$, both unnormalized, even
$$
\left(\sum_j(\|\eta_j-\xi_j\|+\|(1-\Pi)H(\eta_j-\xi_j)\|)^2\right)^{1/2}<\epsilon.
$$
In particular $\left(\sum_j\|H\eta_j\|^2\right)^{1/2}<\Lambda+(1+\Lambda)\epsilon$. These are aggregate bounds including unlikely branches. No claim about the normalized energy of every rare outcome follows.
* With only gates there is one branch and the states stay pure. Uniform coherent accuracy on any fixed finite-dimensional initial code, also against a reference, follows by applying the estimate to a basis with tolerance divided by the square root of the dimension, then using linearity and Cauchy–Schwarz.

The local-operation postulate here means allowing arbitrary local unitaries and finite Kraus families with $\sum C_j^* C_j=1$, evaluated in causal sequence. This implies no signalling to spacelike separated algebras by the unconditioned operation. It does not establish a microscopic switching Hamiltonian or a particular coupling to a probe. For that distinction see [Fewster and Verch on local measurements](https://arxiv.org/abs/1810.06512). The energy bound concerns the field at the specified cuts. There is no uniform bound on room diameter, laboratory hardware, duration, energy between operations or cost to construct the controls.

## A tape, without an infinite supply of blank field states

Assign one basis vector to each finite word. At write number $n+1$, setting $b$ swaps every word $s$ of length $n$ with $sb$. These finitely many swaps have disjoint endpoints. A read of position $i$ splits the active words into the two groups and uses their orthogonal projectors, with identity on unused space assigned to one outcome. It is nondestructive on each ideal word. One may interleave writes and reads, including repeated readings of the first bit, or generate a bit internally by a superposition and a measurement. For a fixed sequence of writes the probability of **ever** reporting an incorrect bit is at most $\epsilon$, by the finite transcript estimate and continuity of probability on the increasing union of failure events. The equivalent statement for ideal random records applies when success is a consistency test on the transcript.

There are infinitely many possible storage states, but only finitely many reachable at each finite step. No finite step performs an infinite shift. The memory can also be left alone. For any fixed finite code one can fit an arbitrarily accurate read in a single sufficiently large, arbitrarily late room. [The obstruction for small readers](Broadcast.md) shows why the size qualifier matters.

## From strong density to control of energy

Use the interaction-free Heisenberg description. A later local block already includes its translation. The initial vector does not acquire an additional intervening evolution in this description.

Take the union of room algebras strictly inside any future cone. It is a directed unital star algebra with bicommutant $\mathcal B(\mathcal H)$ by [Tube](Tube.md). Kaplansky density gives strong approximation of each self-adjoint contraction $K$ by **local** self-adjoint contractions $B$. The same is true with a fixed finite matrix amplification. Plain strong convergence need not control energy. We need convergence on $G=\mathrm{Dom}\,H$ for the norm
$$
\|x\|_+=\|x\|+\|Lx\|,\qquad L=iH .
$$

**Average first.** Write $B_s=e^{sL}Be^{-sL}$ and $B^{(t)}=t^{-1}\int_0^t B_s\,ds$ for $t>0$. All translates lie together in a larger bounded room still inside the cone. Differentiating the shifted interval gives, on $G$,
$$
L B^{(t)}x=B^{(t)}Lx+t^{-1}(B_t-B_0)x .
$$
Indeed write $e^{hL}B^{(t)}x$ as the integral from $h$ to $h+t$ acting on $e^{hL}x$. Existence of its derivative proves domain preservation. The commutator norm is at most $2/t$.

For any finite list $F\subset G$, use the compact set of $e^{-sL}x$ and $e^{-sL}Lx$ for $x\in F,\ 0\le s\le t$. A finite net and contractivity give ordinary strong approximation uniformly there. If the error is $\delta$, the displayed formula gives
$$
\|(B^{(t)}-K^{(t)})x\|_+\le(2+2/t)\delta .
$$
For the ideal $K=\Pi K\Pi$, $K^{(t)}\to K$ in the graph norm on each vector, and the commutators are bounded by $2\Lambda$ independently of $t$. The bounded band permits ordinary norm differentiation of the conjugation. **Fix the window before choosing the local approximant.**

**Keep the operations exactly unitary.** For self-adjoint $B$ with bounded commutator on $G$ of norm at most $r$, let $R_B=(1-iB)^{-1}$, $U_B=2R_B-1$. The inverse maps $G$ into itself for the averaged operators in use. The conjugated inverse is strongly differentiable by the resolvent identity, since the conjugated average is and the conjugated inverses are contractions. The derivative of $e^{hL}R_B x$ at zero then exists for $x\in G$. We have
$$
\|R_B x\|_+\le(1+r)\|x\|_+,\qquad
\|(U_B-U_K)x\|_+\le 2(1+r)\|(B-K)R_K x\|_+ .
$$
For the first inequality apply $\|(1-iB)y\|\ge\|y\|$ to the vector and to its derivative, commuting once. The second is the resolvent identity. The estimates apply first at fixed $t$ and then to the ideal limit. Every desired finite unitary is the square of such a Cayley transform. For eigenphase $\theta\in[-\pi,\pi]$ use $\tan(\theta/4)$, zero off the finite block. To approximate a product choose the outer operation first on the ideal intermediate vectors, then the inner one accurately enough for the fixed continuous outer operation.

**Readouts.** For $m$ outcomes, stack the ideal Kraus operators in the first column. Extend the resulting isometry on the active finite block to a unitary on that block tensored with $\mathbb C^m$, identity elsewhere. Apply the same argument with $H\otimes I_m$. The first column of the resulting local unitary has exact normalization and approximates all branches together in graph norm. Column injection and projection are contractions for this norm. No selected successful outcome is needed to produce a unitary gate.

## Why the approximation lasts

Keep the finite set of **actual unnormalized** vectors after every possible setting and outcome so far. Simultaneously approximate the next finite menu on that set in graph norm, far enough after the preceding room. The directed union allows the whole menu to fit one room. If there are $m$ possible outcomes, use tolerance
$$
\delta_n=\epsilon\,2^{-n-1}m^{-(n+1)/2},\qquad n=0,1,\dots .
$$
For a fixed adaptive policy there are at most $m^{n+1}$ new leaves. The new errors have total Euclidean norm at most $\epsilon\,2^{-n-1}$.

Let $b(x)=\|x\|+\|(1-\Pi)Hx\|$. For each ideal instrument $\{A_i\}$,
$$
\sum_i b(A_i x)^2\le b(x)^2 .
$$
The physical norms conserve their sum of squares and only the idle outcome carries the high component. Use the triangle inequality on the two lists of norms. Hence the old errors do not amplify in this measure. Summing the new errors proves the uniform bound. The total variation estimate uses $|\|y\|^2-\|x\|^2|\le(\|y\|+\|x\|)\|y-x\|$ and Cauchy–Schwarz. The energy estimate follows from $\|Hz\|\le(1+\Lambda)b(z)$ and the ideal band limit. Bounding only the physical state error on the **ideal** inputs could miss a growing energy tail.

This resolves a conditional existence question about writing and retrieval. The schedule can use knowledge of the model, including its infinite future cone. The proof gives no algorithm to find small hardware for an arbitrary theory. A stationary state that encoded a history, with no further rule for using the instruments, would still be a different interpretation.

## Verification

[DomainGate](formal/DomainGate.lean), [GateMetric](formal/GateMetric.lean), [IntervalMean](formal/IntervalMean.lean), [SmoothWindow](formal/SmoothWindow.lean), [KaplanskyWindow](formal/KaplanskyWindow.lean), [IdealWindow](formal/IdealWindow.lean) and [LateGates](formal/LateGates.lean) give the domain estimates and passage from finite strong approximations to graph precision. [Menus](formal/Menus.lean), [BandError](formal/BandError.lean) and [InfiniteSchedule](formal/InfiniteSchedule.lean) give the unbounded schedule. [TreeNorm](formal/TreeNorm.lean), [Adaptive](formal/Adaptive.lean), [TreeBound](formal/TreeBound.lean), [Kraus](formal/Kraus.lean), [BranchStats](formal/BranchStats.lean) and [Register](formal/Register.lean) prove the instrument version, including total variation and energy. The external steps are realization of the graph and spectral band, Kaplansky density, domain differentiation of conjugated operators, the matrix dilation and the choice of logical tape. [Finite tests](checks/register.py) illustrate the two norms and the tree calculation.
