# What distinguishes two area readings on the same history?

In the polarized Gowdy model, **one fixed sequence of radiation expectations recovers log area** for a dense linear space of initial states. These are the states whose evolution in the regular variables is norm differentiable everywhere for one affine choice of the drift. The conclusion survives every propagation with the same action on local oscillator observables and the composition law. It includes arbitrary momentum-dependent endpoint phases.

At any given area the recorded values for **any fixed finite set of frequencies** can all be arbitrarily close to zero on some normalized regular preparation. At fixed finite area the correct limiting value is strictly positive. There is no preparation-independent finite resolution.

## The readout

Use the [signed direct integral and balanced travelling modes](GowdyVolumeUVSum.md), with the homogeneous oscillator omitted. Work first in the **scaled, unsheared** variables $Q=\sqrt{\nu} e^{b/2}q$, $P=p/(\sqrt{\nu}e^{b/2})$. In the $n$-th pair, $\nu=n+1$, let $A_n=|0\rangle\langle 1|$ take a single counterpropagating pair to its vacuum, with the identity on every other frequency. The two tests on a nonzero section $X$ are
$$
 S_n=m(k)\tfrac i2(A_n-A_n^\dagger),\quad
 D=m(k)k,\quad m(k)=\frac{k}{(1+|k|)(1+k^2)}.
$$
Both are [bounded symmetric contractions](GowdyVolumeUVCohTest.lean). They commute with each other. The scalar weight gives the same sign for the signal on both momentum branches and controls the large momentum tail without imposing a band. Its precise choice is incidental. [`mass_pos`](GowdyVolumeUVCohRead.lean) proves strict positivity of the denominator even if the packet extends arbitrarily close to zero momentum.

By [`read_eq`](GowdyVolumeUVCohObservable.lean) the statistic is
$$
 R_n(X) = \nu\,\frac{\langle X,S_n X\rangle}{\langle X,D X\rangle}
 = \frac{-\nu\int m(k)\operatorname{Im}\langle X(k),A_n X(k)\rangle\,dk}
 {\int m(k)k\|X(k)\|^2\,dk}.
$$
A common rescaling or a momentum-dependent phase cancels. At each reading use the same operators and the same numeric factors. The denominator can be small and the factor $\nu$ amplifies measurement error.

## Why the signal is universal within the domain

Write $\alpha_b=e^{-b}/(16\pi)$, $w=8\pi\nu/k$, $g=2\alpha_b k/\nu$. Use the regular momentum $\Pi=P+gQ$ temporarily. For two vectors in the fibre Hamiltonian domain the weak commutator is
$$
 [H,A_n]=-w e^b A_n+\frac g4
 (E_{11}-E_{00}-2E_{02}-2E_{01})_n,\qquad E_{ij}=|i\rangle\langle j|.
$$
The [proof](GowdyVolumeUVCohComm.lean) differentiates a single matrix element on a core, then passes through the closed graph in both arguments. In particular it does not assume that an infinite Hamiltonian sum can be commuted term by term. Each fixed matrix unit moved to higher frequency [converges weakly](GowdyProductEntryTail.lean) to its vacuum expectation times the identity. The commutator therefore gives [`regular_decay`](GowdyVolumeUVCohDecay.lean), $\nu\langle x,A_n z\rangle\to0$.

Undoing the [momentum shear](GowdyVolumeUVShear.md) changes the answer at first order. The derivative of the centered local kick acting on the vacuum at zero is $i|1\rangle/2$. The [rescaled probe change](GowdyVolumeUVCohShift.lean) is uniformly bounded at fixed $k,b$, allowing passage from finite words to arbitrary vectors. Thus if $x$ belongs to the instantaneous domain and $u=\mathrm{chart}(k,b)^{-1}x$, then
$$
 \nu\langle u,A_nu\rangle\ \longrightarrow\ -i\alpha_b k\,\|u\|^2 .
$$
[`fibre_limit`](GowdyVolumeUVCohFibre.lean) also covers off-diagonal elements. [The weighted estimate](GowdyVolumeUVCohWeight.lean) dominates the numerator density by $C_b(\|x\|^2+\|Hx\|^2)$ with a finite explicit $C_b$. This yields [the direct integral limit](GowdyVolumeUVCohLimit.lean) by dominated convergence.

## Reading a history and the stability limit

* [`slice_unique`](GowdyVolumeUVCohSlice.lean) says the instantaneous operator domains, pulled back to this one unsheared space, have only zero in common for different $b$. Each contains a dense space of strong preparations. A regular vacuum in one sheared chart is generally a different preparation in another.
* For $X\ne0$ with $\mathrm{frame}(a)X$ in `allData s a`, [`trajectory`, `ordered` and `decode`](GowdyVolumeUVCohTrajectory.lean) prove
  $$
   R_n(U(a,b)X)\to\alpha_b,\qquad -\log(16\pi R_n(U(a,b)X))\to b.
  $$
  The argument of the log is eventually positive. Every pair of distinct readings on this history is eventually ordered correctly, with the required frequency allowed to depend on both readings and on $X$. The [propagation characterization](GowdyVolumeUVInfer.md) and exact phase cancellation extend this beyond the regular affine evolution. The strong-preparation hypothesis is at launch. Differentiability in an arbitrary later phase convention is unnecessary.
* [`finite_blind`](GowdyVolumeUVCohFinite.lean) approximates an unsheared vacuum packet by normalized regular data at the chosen reading. It proves the finite-set failure above. More generally [`no_margin`](GowdyVolumeUVCohStability.lean) rules out any fixed norm-continuous binary acceptance probability with uniform worst-case error below one half on two such families. This compares **different** preparations. It is compatible with eventual separation for each fixed history.

The statistic requires ensemble expectations. It does not supply a single-copy perfect time measurement. Even though the operators on this Hilbert space are fixed, the identification of the scaled field with the unscaled metric field uses $b$. A physical protocol specified directly in the original field variables needs a separate argument. Area was already used in the reduction, so the inference alone cannot establish emergence of time from a timeless theory.
