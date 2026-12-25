# One stationary universe that passes four tests for time

## The result in plain language

Imagine three labs. Each has a switch, a lamp and a copy of a dial whose symbols have no dates. Nobody is told which lab comes first.

1. Ignore the dials. The lamps look like independent fair coins under every switch setting.
2. Include the dials. Changing the switch in one lab changes how the dial and another lab's lamp agree. Compare all such changes. Exactly one ordering of the labs works.
3. Use any other copy of the dial. Even reduce its three symbols to **any** nonconstant yes-or-no question. The ordering remains the same.
4. Examine an independent bank of quantum probes. Distances between the states sort the dial symbols into exactly the same sequence, up to reversal. Their inferred gaps add. Single-switch experiments predict the full joint distribution under multiple simultaneous changes.

All four statements hold in the example below. **Every dial and lamp observable commutes with the stationary law.** No term puts one outcome into memory after another. The apparent sequence comes from how different controls and reports couple to an unordered set of cells.

This refutes a particular sufficient test for the production of time. It leaves open whether a physical theory with stronger restrictions on internal operations can do better. It also illustrates a positive claim that can survive the counterexample. A shared record can turn invisible correlations into a uniquely ordered, predictive description.

## 1. Inputs admitted without an order

There are $n\ge3$ named labs and $m\ge1$ named cells. At each lab $i$ specify a distinct subset $B_i$ of the cells. No set is required to contain any other. There is no graph of directed links or ranking in the definition. A lab couples its **setting variable** $U_i\in\{-1,1\}$ to cells outside its set, and its **report** $V_i\in\{-1,1\}$ to cells inside. This distinction between roles is supplied. It is the physical asymmetry we will test.

The central label $K$ takes the same number of values as there are labs. Give the correspondence between labs and symbols an arbitrary permutation, unknown to the investigator. For the proof only, name each symbol after its corresponding site. Write

$$
h_i(k)=\mathbf 1_{k=i}-1/n .
$$

For each cell $\alpha$ form two ordinary sums. Define the scalar coupling by

$$
G(u,v,k)=\sum_\alpha
  \left(\sum_{i:\alpha\notin B_i}h_i(k)u_i\right)
  \left(\sum_{j:\alpha\in B_j}v_j\right).
\tag{1}
$$

A term only knows whether a cell belongs to a set. There is neither a transition rule nor a numerical clock value. Let $\lambda>0$ be small enough that $\lambda\max |G|<1$; for instance $\lambda<1/(mn^2)$ suffices. For freely selected switch biases $-1<x_i<1$ take the law

$$
P_x(k,u,v)=\frac{1+\lambda G(u,v,k)}{n\,2^{2n}}\prod_i(1+x_i u_i).
\tag{2}
$$

Every configuration has positive weight. Summing over $v$ removes $G$, so these weights sum to one. Summing instead over $k$ removes it as well. Every $U_i$ has mean $x_i$, the $U_i$ are mutually independent, and the ordinary $V_i$ are independent fair bits under every choice of $x$.

## 2. A physical stationary realization

Give each lab a copy of $K$. On the joint clock, copies and probe banks take the common kernel of commuting penalties:

- A unit penalty for disagreement across each edge of any connected tree of copies.
- Conditional on $K=k$, each probe qubit for cell $\alpha$ must be in state $|0\rangle$ if $\alpha\notin B_k$ and $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ otherwise. The penalty is the projector orthogonal to that specified state. All banks are prepared from the classical label. They can be compared without copying an unknown quantum state.

The constraints commute because they are diagonal in $K$ and act on different probe qubits. One controlled projector per probe is enough. Take the Gibbs state at inverse temperature one **within this fixed sector** with energy

$$
H_x=-\log(1+\lambda G(K,U,V))-\sum_i\log(1+x_i U_i).
\tag{3}
$$

Each replacement of $x_i$ affects only its own physical term. The sector, the other terms, and the rule for weighting the state are unchanged. The trace within each $(k,u,v)$ block is one before weighting. This realizes exactly (2), with arbitrarily many disjoint perfect copies. All the dial symbols, switch variables and report bits commute with the full law.

Equivalently, for an exactly fixed energy description, tensor an inaccessible matching copy of each block and give it the opposite energy. The weighted purification then has total energy zero. This alternative supplies the weights separately and changes the matching term with the chosen field. The local replacement claim above uses (3), not this purification.

**What this costs.** The zero-penalty sector is a physical restriction. It can be taken as the state space or imposed in a large-penalty limit. Equation (3) is generally a many-body interaction. No spatial locality of its full logarithm is asserted. A change of field compares complete equilibrium laws. It is not an operation performed by an isolated lab on its share of an unchanged state. The distinction is essential. The internal production of an independently usable switch remains outside the model.

The dial can also be embedded in a genuine finite relative-phase space. Use $n$ energy levels per hand, with paired basis $|\ell,n-1-\ell\rangle$ for $\ell=0,\ldots,n-1$. Put the label states in the discrete Fourier basis of that fixed energy shell. Every constraint on the shell preserves the total free energy. A local calibrated phase step permutes the labels cyclically. The enumeration used to build this optional calibration can be chosen independently of the inferred order. It is not used in the proof or evidence for emergent time.

### A stronger realization with finite pair interactions and internal switches

The many-body logarithm and a hard equality sector are **both dispensable**. The following variant also makes the replacement rule testable against an internal setting register.

Use one central system with classical coordinates $(K,\alpha,i,j,\tau)$. The cell $\alpha$, two lab addresses $i,j$ and sign $\tau=\pm1$ have a uniform product reference weight, allowing $i=j$. All lab pairs are included without reference to any proposed order. Let $0<\eta,\zeta<1$. Use the two factors

$$
 [1+\eta\tau\,\mathbf 1_{\alpha\notin B_i}u_i]
 [1+\zeta\tau h_i(k)\,\mathbf 1_{\alpha\in B_j}v_j].
\tag{3a}
$$

These are strictly positive. For a physical implementation take one factor per lab for each role, equal to one unless the respective central address matches that lab. The negative logarithm of each factor couples the central system to one lab register. Sum over the fair reference sign. The two linear terms cancel, leaving one plus the product of their coefficients. Averaging over the cell and both addresses gives exactly $1+\lambda G$, with $\lambda=\eta\zeta/(mn^2)$. This construction has a central register of size $2mn^3$ and high coordination. Pairwise interactions do not mean spatial locality on a lattice. The additional coordinates are **inaccessible** to the labs and dial readers. The input product weight of the selector should not be confused with its posterior law once the interactions are included.

Give each site a local sign $Z_i$ with a prior weight $\pi_i(z)$ and replace its field factor by $1+r Z_i U_i$ with $0<r<1$. The joint law of all the switches is exactly $\prod_i\pi_i(z_i)$, because the remaining partition function is identical for every choice of the signs. For every sign tuple, conditioning on its value agrees with the entire externally fixed law at $x_i=r z_i$. Replacing **just one** local prior by a different positive prior with mean $b_i$ changes the marginalized nonprogram system exactly as substituting $x_i=rb_i$. A deterministic pin is its limit. This equivalence follows by summing the two weights, without a selection on measurement success. Hence a *single* stationary distribution carries independent switches and all the conditional predictions. Interpreting an internal value as the ability to set that value remains an additional premise. The local replacement family shows exactly which counterfactuals match.

To remove perfect sorting into a subspace, allow each copy $R$ to report through the channel

$$
P(R=l\mid K=k)=w\,\mathbf 1_{l=k}+(1-w)/n,\qquad 0<w<1.
$$

These factors are positive and normalized. Their negative logarithms act on the central system and one copy at a time. They keep the central law fixed, multiply (5) by $w$ when using any one copy, and preserve exactly the same group edges even for a group with many copies. For the latter, missing effects cannot appear because the copies are generated solely from $K$, and each surviving single-copy witness still works. The predictions hold at any nonzero $w$, though the sampling cost can become large. Two independent copies given $K$ disagree with probability $(1-w^2)(1-1/n)$. Every copy’s symbol observable is still conserved.

Likewise use probe density matrices $\rho_0=(I+bZ)/2$ and $\rho_1=(I+bX)/2$, where $X,Z$ here are the two ordinary spin matrices and $0<b<1$. For each cell take the conditional energy $-\log\rho_{\mathbf 1_{\alpha\in B_k}}$ on that probe, controlled by $K$. Both matrices have trace one and are positive definite. This is one finite-temperature Gibbs law on the **whole** state space, with only one- and two-register terms. Terms on different probes commute because the central control is classical. The optional pure rotation probe can be omitted or treated by the same positive mixing. For a calibrated noisy copy the matrix mapping true labels to reports has eigenvalue one on constants and $w$ on zero-sum vectors. Its inverse recovers the conditional probe operators from the measured joint blocks, with the corresponding $1/w$ amplification of errors on the latter subspace.

For the product probe states $\sigma_i$, the independently measurable normalized overlap is now

$$
s_{ij}=\frac{\mathrm{tr}(\sigma_i\sigma_j)}
 {\sqrt{\mathrm{tr}(\sigma_i^2)\mathrm{tr}(\sigma_j^2)}}
 =(1+b^2)^{-|B_i\triangle B_j|}.
$$

The ratio contributed by an unequal cell is $1/(1+b^2)$, since the cross trace is $1/2$ and both purities are $(1+b^2)/2$. Taking the negative logarithm in base $1+b^2$ restores exactly the distances below. In particular the four properties persist without infinite energies, observer-selected outcomes, exact memory copies or a prepared ground sector.

**Implication.** This is a static common-cause model on a star. A local field at a leaf biases the distribution of the unobserved central system. The apparent arrow can therefore depend on what is hidden even when the visible clock and all the program settings pass independence checks. Access to the complete central state would distinguish the implementation. The distinction between an equilibrium replacement and an intervention preserving the source is decisive.

## 3. The joint identification theorem

Define $g_{ij}=|B_j\setminus B_i|$. These numbers are computed from the membership data. They are never input as dates. Summing out $u$ gives

$$
P_x(k,v)=\frac{1}{n\,2^n}
 \left[1+\lambda\sum_{i,j} h_i(k)x_i v_j g_{ij}\right].
\tag{4}
$$

Use the [group criterion](causality/README.md) that places a source before at least one member of any group whose joint report it can change. The group has its own copies of the same clock. Evaluate all settings, including the trials where the clock gives either answer.

**Theorem.** For distinct masks the following statements are equivalent.

1. At least one ranking of the lab responses is possible with access to the dial.
2. Every pair of masks is comparable by inclusion.
3. A unique ranking is possible, and all nonconstant deterministic coarse measurements of the dial give it.

Whenever these hold, the ranking sorts the sizes $|B_i|$. It agrees, up to reflection, with independently inferred probe distances. If masks are incomparable, the corresponding two labs have effects in both directions. If the dial and its correlated probes are unavailable, every ranking is possible using only the lamps.

**Proof.** Choose any nonempty proper set of labels $A$. Vary only the bias at site $i$ by $\Delta x_i$. The changed correlation with the report at $j$ is

$$
\Delta\mathbb E[\mathbf 1_{K\in A}V_j]
   =\frac{\lambda\Delta x_i}{n^2}
      (n\mathbf 1_{i\in A}-|A|)g_{ij}.
\tag{5}
$$

The factor in parentheses cannot vanish. A group admits a response exactly if it contains a $j$ with $g_{ij}>0$. Sufficiency follows by marginalization to $j$. For necessity sum out the other bits in (4). The same criterion works for any nonconstant deterministic grouping by selecting one of its nonempty proper outcome classes.

Now $g_{ij}=0$ exactly when $B_j\subseteq B_i$. Incomparable sets force incompatible directions. If every pair is comparable, distinct sets have distinct sizes and every pair forces the smaller before the larger. Reversing all the cell memberships exchanges the two couplings, reverses every response, and preserves every distance. The direction comes from which side can be controlled. ∎

**No chosen correspondence is needed in the data analysis.** For each switch with a responding target, its exact change profile over the full labels in (4) has one exceptional component. It identifies the corresponding symbol even if labels are permuted. In a chain only the last switch lacks such a target. Its symbol is the unique remaining one. Coarse readings alone need not identify the correspondence, though each recovers the lab order.

**A nonzero error margin.** Suppose for each source the investigator can compare settings separated by at least $d>0$ in that coordinate. Use one copy with known fidelity parameter $w>0$ and one nontrivial binary grouping $A$. For a directed edge, the change in the probability of the event $R\in A,V_j=+1$ has magnitude at least $M=w\lambda d/(2n^2)$ by (5), since $g_{ij}$ and the absolute grouping coefficient are positive integers. For a missing edge it is zero. If each event probability is known to absolute error strictly below $M/4$, thresholding absolute differences at $M/2$ recovers the full graph and hence the correct ranking verdict. This assumes simultaneous accuracy of the estimates. It is not a finite-sample guarantee by itself.

## 4. Intervals from independent probe states

Write $|\psi_k\rangle$ for one bank conditioned on the full label. Every unequal cell contributes a squared overlap of $1/2$ and each equal cell a factor one. Thus the completely unordered table of squared overlaps $s_{ij}$ gives

$$
d_{ij}=-\log_2 s_{ij}=|B_i\triangle B_j|=g_{ij}+g_{ji}.
\tag{6}
$$

This distance is independently measurable, without access to the switching response. When an order exists it equals $\big||B_i|-|B_j|\big|$, hence $d_{ik}=d_{ij}+d_{jk}$ for ordered triples. The endpoints are the farthest pair. Distances from one endpoint recover all coordinates, with a free origin and reflection. The conversion from overlaps to cell counts presumes this probe model. It does not give seconds.

An even stronger imitation is possible. Add another independently measured two-level probe with components $(1,z_k)/\sqrt2$, where $z_k=\prod_{\alpha\in B_k}e^{i\theta}$ for a fixed $\theta$. This is a static function of the same bits. Conditional states lie exactly on one rotation orbit with angle $\theta |B_k|$, at precisely the spacings inferred from the first bank. Choosing $0<\theta<\pi/m$ gives ray angles $\theta d_{ij}/2$ on a chain, so even the [unequal-spacing interval test](chronology/README.md) passes. Other frequencies can be added the same way. The phase law is engineered and supplies the rate. It demonstrates why fitting a dynamical equation to the conditional curve cannot by itself certify that the equation was enacted.

**A stronger way to falsify the static model.** Fix $\lambda$ and the switch calibration independently. Equations (5) and (6) then make exact cross-predictions. For a binary grouping the magnitude of the response, divided by its known prefactor, must equal the directed gain. The sum of the two inferred gains must match the log-overlap distance. Furthermore (4) is affine in all the switch biases together, so mixed second differences between distinct switch settings must vanish. A failed identity rejects this model. It would not reject every static imitation.

## 5. What made the four tests agree?

In this construction there is a distinction among four meanings of removing measurement.

| Change | Result |
|---|---|
| Keep the apparatus and report only the lamps | No response reveals a ranking. |
| Expose just one nonconstant grouping of the shared label | Every directed edge reappears on a chain. |
| Remove all redundant copies while retaining the central register and the same weighting rule | The joint correlation with the central register and the mathematical ordering are unchanged. No copies are needed for their existence. |
| Set $\lambda=0$ and keep all copies and probes | Perfect agreement and the same geometry survive. All switch effects vanish. |

This is particularly restrictive for an explanation based on measurement alone. **Measurement records are neither necessary for the underlying correlation in this model nor sufficient for its directed response.** Access to a record is necessary if the allowed alternatives are exactly the lamps with or without that record. Calling the central register itself a record would change which necessity claim is tested. The alternative without any label in [the response study, §3](causality/README.md) gives a separate clock-free order example.

The model contains no assumptions of temporal adjacency, equal steps, a first event, signal propagation, low initial entropy or a blank memory. There **is** a static inclusion relation when the masks happen to be nested. It is an ordering resource and is identified explicitly. The coupling distinguishes settings from reports. If the same local fields could also bias the recipients' reports while keeping the clock neutral, the obstruction in [Theorem B](causality/README.md) would forbid this result. The construction meets the counterexample's goal precisely because a non-temporal relation and a control restriction can jointly imitate the proposed tests.

**How much hidden change is necessary?** The [source calculation](causality/Source.md) gives an exact answer for any explanation that uses a shared source and an unchanged rule for reading remote reports. For the example of sizes $3,0,1$, changing the switch at the empty mask between $-2/3$ and $2/3$ forces at least $1/36$ total variation in the complete source, even though the visible dial never changes distribution. One stationary family reaches every individual switch bound simultaneously. This supplies a quantitative test if independent information about the stability of the source is available.

A stronger test could constrain what a lab can do to a *particular recorded history*, without granting independent re-equilibration of the universe at each setting. A local trace-preserving operation alone leaves disjoint marginals unchanged. Permitting an ordered channel at this point would simply supply part of what must be explained.

## 6. Checks

[Joint.lean](causality/Joint.lean) proves that the gain constraints admit a rank assignment exactly for nested masks, agreement with the cardinality order for distinct masks, additivity, and survival of the nonzero gain under all proper binary groupings. It also checks the exact finite sum reducing the pair interactions to (1) and the local program average. The Hamiltonian construction, probability reductions and probe realization are written proofs.

The [exact script](causality/check.py) enumerates the 336 ordered triples of distinct masks on three cells. Exactly 108 yield a unique listing and 228 permit none. For a scrambled chain of sizes $3,0,1$ it builds the law from (1), tests all six nonconstant binary groupings, identifies the label correspondence and checks 96 joint probabilities at four held-out settings by adding single-switch differences. The pairwise implementation with $\eta=9/10$ and $\zeta=15/16$ reproduces all 192 weights of the conditional classical core, including all switch-variable assignments. Noisy copies and mixed-probe formulas are written derivations. The tests are synthetic consistency checks. No laboratory data were used.
