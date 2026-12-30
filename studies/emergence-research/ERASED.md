# Recovering a clock when the measurement order was never saved

A batch starts on a fresh system. At each of at most four steps, independently sample a label from the **same** specified probability list. Apply its two-outcome projective test, including the Lüders state update. At the end keep a single bit, the parity of the number of negative answers. Erase all individual labels, answers and their order. The batch length and the probability list are known experimental settings. Repetition determines the bias of the bit for each setting.

**Candidate result.** In a large class this suffices to predict every ordered experiment, including experiments that choose the next question from past answers. The competing apparatus can have arbitrarily many levels and need not be a clock. In a second version, among ground-clock models, one can recover time units relative to each other, the generator and the internal history even in the presence of many equal energy gaps. For that version we have two clocks for which the fourth step is indispensable. See [the cycle test](CYCLES.md).

There is also a formulation using only **static** data. Supply moments through degree four of individual observables that are weighted sums of the questions. This uses a stronger laboratory capability per setting. The proof shows exactly how these two data sets are equivalent. Neither protocol supplies time labels or a succession of saved answers. The first protocol assumes successive, independently randomized operations. The second assumes the ability to measure the specified collective observable. The physical implementation and the occurrence of events remain assumptions.

## 1. Information in the parity bit

Use the [questions and source model](THREE.md#1-the-conditions). There are finitely many labelled projections $P_j$, including a dummy identity, a unit input $g$, and no ancillary operations. Define $A_j=2P_j-I$, $X_\lambda=\sum_j\lambda_jP_j$, $S_\lambda=2X_\lambda-I$ for a probability vector $\lambda$. If $F_n$ is the observed bias, even minus odd, then
$$
             F_n(\lambda)=\langle g,S_\lambda^n g\rangle.              \tag{1}
$$
Indeed one step in the backwards computation of the expectation maps an effect $B$ to
$$
  \sum_j\lambda_j[P_j B P_j-(I-P_j)B(I-P_j)]
                       = (S_\lambda B+B S_\lambda)/2 .
$$
Starting from $I$ gives (1). The sign is the product of all answers. No access to the outgoing state is needed.

Shifting and scaling gives $m_k(X)=\langle g,X^k g\rangle$ through $k=4$ for every convex combination. By homogeneity the polynomial is known throughout the positive cone. Thus it is fixed for all real coefficients. Only the actual measurements are restricted to probabilities. The complex extension of the **symmetric** multilinear form can also be computed by polarization. It does not give an arbitrary ordered product directly.

There is a finite design. For every multiset of $k\le4$ labels allow the probability list given by its normalized counts. For such a multiset compute the $k$th moment of the *sum* of those projections by scaling. To get a symmetric tensor entry on $k$ chosen slots, sum these moments over all subsets of slots with coefficient $(-1)^{k-|S|}/k!$. The empty term is zero for $k>0$. Inclusion-exclusion leaves just the $k!$ orders, averaged. For $n$ ordinary labels this uses at most $\binom{n+4}4-1$ lists, some repeated, and the four possible nonzero lengths. A dummy step can be skipped. The result concerns exact distributions, with many trials per bias needed at high precision.

## 2. No clock assumption on the competing device

On the reference require the visibility and connectivity of [THREE](THREE.md#1-the-conditions). In particular $v_i=P_i g$ together with $g$ span $(ig)^\perp$ over the reals. Operators in the following test are **real** linear combinations of the projections, including $I$. For each pair $i,j$ set $X=P_i+P_j$. Require a combination $Y$ with
$$
           Yg=Xg,\qquad Y^2 g=a g+bY g
           \quad\text{for some real }a,b.                          \tag{2}
$$
This is a linear feasibility check on the reference since $Y^2g=Y(Xg)$. It is imposed only there. It is enough that the span contain all couplings $|x\rangle\langle g|+|g\rangle\langle x|$ with $x\perp_{\mathbb C}g$. Indeed add $\langle g,Xg\rangle I$ to the coupling with $x=Xg-\langle g,Xg\rangle g$. Smaller spans are possible.

**Conclusion.** Agreement of all the biases (1) through length four forces a real-linear isometry $W$ with $Wg=g'$ and $W P_i=P'_iW$ for every setting. Every ordered word of outcomes then has the same probability. Complex amplitudes have exactly the single conjugation parameter of [THREE, equation (2)](THREE.md#1-the-conditions). This includes arbitrary Hilbert dimensions for the competing instrument. A mixed competing input may be purified. This conclusion addresses the **tested** settings. An arbitrary extension to untested settings is unconstrained.

### Proof

Write $(x,y)=\operatorname{Re}\langle x,y\rangle$. The quadratic form $m_2$ determines all $(Ug,Vg)$ by polarization. With $Z=X-Y$, the conditions $Zg=0$ and $Y^2g=ag+bYg$ transfer to the rival. The first is $m_2(Z)=0$. For the second take the squared norm of the residual. It is
$$
 m_4(Y)-2b m_3(Y)+(b^2-2a)m_2(Y)+2ab m_1(Y)+a^2 .
$$
It vanishes identically for a valid certificate.

Now $m_3(U+Z)-m_3(U)=(Ug,ZUg)$ because $Zg=0$. Polarizing in $U$ fixes every $(Vg,ZUg)$. Therefore the data fix
$$
             (Vg,X^2g)=a(Vg,g)+b(Vg,Xg)+(Vg,ZXg).                \tag{3}
$$
Subtract the two linear terms in $X^2g=v_i+v_j+P_i v_j+P_j v_i$. With $V=P_k$, this determines $R_{ikj}+R_{jki}$ where $R_{ikj}=(v_k,P_i v_j)$. These are the three pairwise sums of the three possibilities for the middle question, by symmetry in the outer slots. Hence each $R$ is known. The expansion of $m_4(X)=\|X^2g\|^2$ then determines $(P_i v_j,P_j v_i)$ since the individual squared norms are already among the $R$.

These are precisely the Gram data used in [the common isometry proof](THREE.md#2-proof-from-the-probabilities). For each $i$ match $(v_j,P_i v_j)_j$. The resulting isometries agree on $(ig)^\perp$. The cross term just obtained makes them agree on the last direction along each active edge. Connectivity completes the proof. The result uses all four moments, but requires no estimate of a noncommuting word from its symmetrization in general.

## 3. Why this applies to clocks

Take a simple $d$-level Hamiltonian with ground $g$, $d\ge2$. Set the lowest energy to zero. Assume $Pg$ has a nonzero component at every level. Write $E$ for the set of positive energies. First suppose
$$
                         (E+E)\cap E=\varnothing .                 \tag{4}
$$
Frequencies of transitions out of the ground are then distinct from all transitions among excited states. In the real span of the complete orbit $P_t=e^{-itH}Pe^{itH}$, each of their cosine and sine coefficients is available separately. This follows by linear independence of finitely many exponentials, including in the presence of coincidences among the *other* gaps. Since the ground column is visible, the span contains all couplings needed above.

**A linear number of undated settings suffices.** Use $n\ge 4d-2$ generic dates for this fixed reference. With probability one under any joint law with a density, visibility and connectivity hold by [THREE, section 3](THREE.md#3-which-clocks-satisfy-the-test). To prove (2), fix the at most two actual settings in the pair and put $x=Xg-\langle g,Xg\rangle g$. If $x=0$, use a scalar. Otherwise consider the real-linear evaluation
$$
                   T\longmapsto (Tg,Tx)
$$
on the span of self-adjoint test matrices. Its image has dimension at most $4d-4$. The two diagonal expectations are real and the two cross expectations are conjugates, giving four independent real constraints since $x\ne0$ and $x\perp g$. The remaining $n-2$ dates span this image on the full orbit almost surely. Indeed some maximal minor is nonzero by the definition of the image, so its analytic zero set is null. Fubini and the finite list of pairs allow all tests simultaneously. Include the identity separately. The required coupling can be matched on $g,x$, which is enough for (2). This argument leaves room to lower the count.

Thus the same generic $4d-2$ settings as in [the finite calibration theorem](CYCLES.md) suffice for both conclusions. **Within the ground-clock model** one recovers the visible time scale and all other dates on the orbit, with the periodic qualification there. **Against an unrestricted set of Lüders instruments** the conclusion is about all future records on the tested alphabet and the real isometry. A clock on the untested labels cannot be forced from that broader class.

## 4. Why two parity readings can miss all the change

For two settings the parity data determine the real Gram matrix of the $P_i g$. They do not directly give the probability of both yes answers in a specified order. In fact $\langle g,P_i P_j P_i g\rangle$ becomes available at degree three by polarizing $m_3$ with two copies of $P_i$ and one of $P_j$. The other two terms reduce to the known real Gram entry by idempotence. This gives the same [ground-state decision about change](RECORDS.md#5-a-two-measurement-decision-about-change) as two fully recorded interventions, whenever the calibrated profiles and differentiability assumptions there apply.

Three is sharp for this decision. Let $H=\operatorname{diag}(0,1,3,4)$, $g=e_0$ and $u=(1,1,1,1)/2$. Project onto $u$ and one of the two orthogonal complements
$$
         w_0=(0,1,-3,2)/\sqrt{14},\qquad w_1=(0,1,-1,0)/\sqrt2.
$$
In either model $Pg=u/2$, so all parity data of degrees one and two agree for every distribution of dates. In the first, $\langle w_0,Hu\rangle=0$ so the compressed history is a constant ray. In the second, both diagonal energies in $(u,w_1)$ equal two and the off-diagonal is $-1/\sqrt2$. Thus its squared distinguishability from the initial ray is $\sin^2(t/\sqrt2)$ and reaches one. Both clocks have a pure unique ground, the same Hamiltonian and the same rank. [Exact arithmetic](verification/erased.py).

## 5. Earlier work and scope of the claim

[Schwonnek and Werner](https://arxiv.org/abs/1802.08342) study distributions of real linear combinations of arbitrary observables and their [generalized Wigner distribution](https://arxiv.org/abs/1802.08343). [Dressel et al.](https://arxiv.org/abs/1805.00667) give sequential access to nested anticommutators for observables squaring to identity. Equation (1) follows easily from this established mechanism. [Liu et al.](https://arxiv.org/abs/2409.02470) use randomized measurements to certify temporal correlations via a pseudo-density matrix. [Hayashi](https://arxiv.org/abs/2605.04571) studies causal order with restricted projective data. See also the [temporal certification comparisons](THREE.md#7-prior-work-and-scope) and [Consensus searches C427–445](CONSENSUS.md#c427). Priority needs to be checked for the precise inverse results, especially (2)–(3) and the [resonance test](CYCLES.md).

The related concepts are different. A positive self-adjoint generator, a pure source at one end of its spectrum and a family generated by translations are prior assumptions in the clock application. The algebraic isometry theorem takes only the projection instrument model and conditions on the reference. Neither a laboratory arrow nor a universal cosmological time follows.
## 6. Formal scope

[ParityReadout](ModularTime/ParityReadout.lean) proves the full sign recursion for independent draws. [ErasedMoments](ModularTime/ErasedMoments.lean) extends agreement on probability vectors through degree four to agreement on all real pencils. [TestPencil](ModularTime/TestPencil.lean), [Refocus](ModularTime/Refocus.lean), [PencilGram](ModularTime/PencilGram.lean) and [PencilLift](ModularTime/PencilLift.lean) prove the algebraic correction, recovery of the Gram entries and the common real isometry. [ErasedRecords](ModularTime/ErasedRecords.lean), theorem `ModularTime.Three.erased_records`, concludes equality of all ordered outcome probabilities and the one-parameter amplitude formula. The theorem is for a finite label alphabet and exact expectations of every probability list, with the identity setting in both models. The finite interpolation count, generic choice of settings, infinite-alphabet extension and the physical interpretation are separate mathematical arguments. [Reconstruction directly from a supplied data table](ORIGIN.md).

