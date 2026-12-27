# Can the observer keep proof that the actuator was genuine?

**In the two-ring example a reversible reader with independent memory of full rank cannot learn anything about a particular counterfeit while keeping both devices in their respective solution spaces.** This holds even if the reader controls every physical part of the device. At the other extreme, reaching the unrestricted optimal score while staying in the solution spaces requires and suffices that the old memory occupy at most one third of its available dimensions. The optimal construction erases the distinction from the device. If both full states must be preserved, even unlimited extra memory does not help.

This tests a particular pair of alternative laws, not the four-action calibration in [the independent audit](../audit/README.md). It is a finite variant of information versus disturbance. See [Koashi and Imoto (2001)](https://arxiv.org/abs/quant-ph/0101144) and [Kuramochi (2017)](https://arxiv.org/abs/1710.01599) for the broader problem of information obtainable while preserving states. The rank threshold below uses the geometry of these two specific solution spaces and a closed reader.

## Data common to all four tests

In [the pair-interaction example](../mediator/README.md) the genuine actuator acts on the target. The substitute leaves the target disconnected and changes a second port. Both the perfect memory and every test confined to a definite dial reading agree on the stated ensemble. Take equal prior odds for the two laws and any fixed $0<t<1$ in that example.

Let $P,Q$ be the projectors onto the two solution spaces. There are orthonormal bases $u_i$ of the first, $v_i$ of the second, with

$$
\langle u_i,v_j\rangle=c_i\delta_{ij},\qquad
\rho=\sum_i w_i |u_i\rangle\langle u_i|,\quad
\sigma=\sum_i w_i |v_i\rangle\langle v_i|,\quad w_i>0 .
$$

Here both spaces have dimension 32. On 16 directions $c_i=1$ and $u_i=v_i$. The other 16 pairs lie in mutually orthogonal two-dimensional planes, with $0<c_i<1$. Group these pairs by the eight values of the three material bits $q,o,m$. Each group has two pairs of combined weight $1/16$ and overlap

$$
c=37/45,\ 1/45,\ 1/45,\ 1/45,\ 19/45,\ 1/45,\ 19/45,\ 1/45 .
$$

These values follow from the explicit signed-permutation overlap count in [check.py](../mediator/check.py). The common space has dimension 16 and the span of both spaces dimension 48. There is **no** direction in one space orthogonal to the entire other space.

Writing $s_i=\sqrt{1-c_i^2}$, the unrestricted optimum is
$P_*=(1+\sum_i w_i s_i)/2=0.7306536435\ldots$.
Indeed the difference of the two pure projectors in each nontrivial plane has eigenvalues $\pm s_i$. An effect in $[0,I]$ maximizes the difference in probabilities by accepting the positive eigenspace and rejecting the negative eigenspace. The common space contributes no information.

In what follows the **same** reader must work under both hypotheses. Allowing a reader to know the hidden law or to use its identity as an input would defeat the test. Channels, projections and unitaries below describe compatibility and possible access. No application time or sequence is derived.

## 1. Full-rank memory, preserving the two solution spaces

Let the entire reader memory have dimension $n$ and begin in a state $\tau$ independent of the tested device. Consider any joint unitary $U$. Require its output on $\rho\otimes\tau$ to have device support in $P$ and likewise on $\sigma\otimes\tau$ in $Q$. The only accessible evidence at the end is in the memory. Include all work registers and discarded hardware in this accounting if they belong to the reader.

If $\tau$ is full rank, the two input supports are exactly $P\otimes I$ and $Q\otimes I$. In finite dimension $U$ maps each onto itself and commutes with both projections. Write

$$
U(u_i\otimes z)=\sum_j u_j\otimes A_{ji}z,\quad
U(v_i\otimes z)=\sum_j v_j\otimes B_{ji}z.
$$

Applying the opposite projection gives $c_i A_{ji}=c_j B_{ji}$ and $c_j A_{ji}=c_i B_{ji}$. Since $c_i+c_j>0$, $A_{ji}=B_{ji}$. The memory reductions are therefore identical for each matched pair, hence identical for the two ensembles. **Success is exactly $1/2$.** No assumption of maximally mixed memory was needed. Requiring exact support preservation even for an extremely small occupied eigenvalue is a strong condition.

## 2. A sharp threshold for attaining the global optimum

Now let the memory have rank $r$ in dimension $n$. Keep the closed unitary, product assumption and two sector requirements. The answer is

$$
\boxed{P_*\ \text{is attainable from the memory alone}\quad\Longleftrightarrow\quad n\ge3r.}
$$

**Necessity.** Diagonalize $\tau$. For every occupied old eigenvector $z$, the reader defines a device test with success at most $P_*$. Equality of the weighted average forces equality for each such $z$. In a nontrivial plane let $e_+,e_-$ be the positive and negative eigenvectors of the difference of projectors. Optimality requires the memory effect to be the identity on $U(e_+\otimes z)$ and zero on $U(e_-\otimes z)$. This follows because an effect attaining expectation one or zero has the vector as an eigenvector. Both $u_i$ and $v_i$ have **nonzero** coefficients on both $e_+,e_-$, as their overlap lies strictly between zero and one.

Apply the memory effect and its complement to $U(u_i\otimes z)$ and $U(v_i\otimes z)$. They commute with both device projections. This isolates each of the two images separately in **both** output sectors. The images of common rays also lie in both. Thus the entire $48r$ dimensional input span must fit in the $16n$ dimensional common output space. Unitarity implies the inequality.

**Sufficiency.** Use a basis of that span consisting of 16 common vectors, 16 positive and 16 negative vectors, each with $r$ old labels. Map the vector numbered $j$ in each group to the $j$-th common device vector and store the group and old label in $3r$ memory slots. This is an isometry of the input span and extends by basis completion to a unitary. Reading the group obtains the optimal answer. The old label has not been thrown away. The device is confined to the common space, so the operation need not preserve either full state.

This is a threshold for **optimal** discrimination, not for any advantage. There is no claim of zero information at all intermediate ranks. The construction needs a spare factor of three in support dimension. A qubit in a known pure state by itself does not suffice here. A three-level system in a known pure state does. Correlations with extra systems or a reader allowed to discard into an uncounted environment change the resource accounting.

## 3. Preserving both full states

Give the reader arbitrary ancillary systems and an arbitrary quantum instrument. If the device marginal must be exactly $\rho$ or $\sigma$, respectively, the reader obtains **no distinguishing information**, even with unused dimensions.

To prove it, represent the instrument by one isometry to device and environment, retaining all operation indices in the environment. This mathematical enlargement grants access and does not presume that a physical blank exists. Expand the images of $u_i,v_i$ with the same two output bases as above, this time using environment vectors $a_{ji},b_{ji}$. The output supports ensure there are no other components. Preserving the diagonal weights gives

$$
\sum_i w_i\|a_{ji}\|^2=\sum_i w_i\|b_{ji}\|^2=w_j.
$$

Isometry gives $\sum_j c_j\operatorname{Re}\langle a_{ji},b_{ji}\rangle=c_i$. Substitution yields

$$
\sum_{j,i} c_j w_i\|a_{ji}-b_{ji}\|^2=0 .
$$

Every coefficient is positive. Thus all paired environment vectors coincide, proving equality of the two reader states. The full-state assumption cannot be replaced by a test of sector membership alone in view of Section 2.

## 4. Disturbance if we read a projection directly

There is a different sharp result for an ordinary two-outcome projection $M$ on the device with no subsequent correction. Let $L$ be the probability, averaged over the equal priors, of leaving the corresponding solution sector under the **unread** test. For pair $i$ put

$$
d_i=\langle u_i|M|u_i\rangle-\langle v_i|M|v_i\rangle,\quad
a_i=\|(I-P)M u_i\|,\quad b_i=\|(I-Q)M v_i\|.
$$

Both unread outcomes have equal leakage for a given vector. Thus $L=\sum_i w_i(a_i^2+b_i^2)$. Evaluate $\langle u_i|M|v_i\rangle$ by projecting $v_i$ onto $P$, then independently by projecting $u_i$ onto $Q$. The remainders have magnitudes at most $s_i a_i$ and $s_i b_i$, so

$$
c_i^2 d_i^2\le 2s_i^2(a_i^2+b_i^2).
$$

At the unrestricted optimum every nontrivial pair has $d_i=s_i$. This forces

$$
L\ge \frac12\sum_{i:c_i<1} w_i c_i^2
=\frac{37^2+5+2\cdot19^2}{32\cdot45^2}
=\frac{131}{4050}\approx3.235\%.
$$

The positive-eigenvector test attains this. In a nontrivial plane the two acceptance probabilities are $(1\pm s_i)/2$. Each vector leaks its Bernoulli variance $c_i^2/4$ through the yes component, and the same through the no component. Choose a constant answer on the common sector. This cost concerns a direct projection. The reset in Section 2 is a different operation, so there is no universal claim of a 3.235% cost for arbitrary instruments.

## 5. Retaining the lever itself

The [general retention theorem](Retention.md) also applies to this device **without** a counterfeit. Take the event “memory sign is positive” at the odd readings of one ring including the associated helpers. Its conditional effect on the solution coordinates is the projection $(I+Z_O Z_Q^b)/2$. A stable global version exists. In fact the block-diagonal observable that at position $d$ reads $V_d Z_O Z_Q^b V_d^\dagger$ leaves the whole solution space invariant. At the designated readings it is the ordinary memory sign. Away from them its physical support changes.

Pool the corresponding readings of **both** rings while demanding a single unqualified answer. At $q=1$ each logical lever has the opposite answer on the two rings. The sample probability is $44/90$ and the conditional effect in that sector is $I/2$. Now a truthful projection must have worst-case unread leakage at least $2(22/90)(68/90)=748/2025$, attained by the general construction. Permanence depends on which physical question the record must continue to answer. The comparison did not take either ring to be earlier.

[Counterfeit.lean](Counterfeit.lean) proves the entrywise intertwining, eigenvector extraction, dimension arithmetic, arbitrary finite-array no-information argument, projection cost and exact scalar endpoint. Complex components are split into real coordinates in the finite sums. The physical reductions, optimality and isometry extension are written proofs. [The exact checks](../mediator/check.py) reconstruct the overlap counts, cost and example rank embeddings.
