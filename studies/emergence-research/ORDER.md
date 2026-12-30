# How much order can a record carry?

Two known yes/no tests are performed once each, in a hidden, fair order. Their answers will be revealed together, labelled by **which question** they answer. Before the answers arrive, the observer can make one fixed measurement on the output and store a classical result. How often can the observer identify the order?

**A six-valued record suffices for 93.30% accuracy. No five-valued record can reach that accuracy, even with larger quantum systems.** If either unread test would leave the input undisturbed the ceiling drops to 88.34%. If both would, it drops to 75%. These statements assume ideal binary projective tests with the Lüders update, no access to an apparatus or timestamp, and no intervention between the tests. They are mathematical predictions. The game already has a first operation and a second operation.

## Results and scope

Let $A,B$ be Hermitian involutions on any finite-dimensional space, $s,t=\pm1$, $P_s=(I+sA)/2$ and $Q_t=(I+tB)/2$. In the first order the branch is $Q_t P_s$, in the second $P_s Q_t$. The same input, instruments and final interface occur in both orders. A spectator entangled with the input can be included, with $A,B$ extended by the identity. An inaccessible spectator is traced out. The commutator conditions below concern the **whole accessible input**, including any accessible spectator. Let $\mathcal D_A(\rho)=\sum_s P_s\rho P_s$ and similarly for $B$. This unread test leaves $\rho$ invariant exactly when $[A,\rho]=0$.

| Constraints on the input | One measurement before labels, classical record only | Quantum output available after labels |
|---|---:|---:|
| Both unread tests preserve it | $3/4$ | $1/2+1/(2\sqrt2)$ |
| At least one preserves it | $1/2+(T+R)/8\approx0.8834463072$ | $(5+\sqrt5)/8\approx0.9045084972$ |
| Unrestricted | $P_\star=1/2+\sqrt3/4\approx0.9330127019$ | $P_\star$ |

Each entry optimizes the signs, input and permitted measurement. $T,R$ are specified [below](#one-undisturbing-test). The first column is attained by two, three and six possible values respectively. A decoder may use classical randomness. It cannot have uncounted quantum memory, a second copy or an extra outcome correlated with the unknown order. Randomizing strategies independently of the order cannot improve the optimum. The score is unconditional, including every trial.

Two related comparisons have different rules.

* **Labels alone.** The optimal success over inputs and tests is $3/4$, by [Wu, Theorem 1](https://arxiv.org/pdf/2611.24604#page=4), and is $1/2$ when both unread tests preserve the input. The Bell example reaching $P_\star$ also gives $1/2$ from the labels alone.
* **Match every report or fail.** Constrain the final record to predict the whole list of answers, and let the decoder see only match versus mismatch. The best success is $7/8$. This has a direct connection to the repository's [static history score](../../processed/observer-arrow/history/README.md#1-what-an-order-is-supposed-to-explain). A score on a hypothetical word of projectors can be defined without running this game.

A score above the middle fixed-reader bound rules out *both* unread-test invariances individually. It cannot by itself rule out stationarity. For example, the optimal four-dimensional experiment can run inside one energy eigenspace of a larger system with a nonconstant Hamiltonian. Conversely, for an actual Gibbs input on the whole accessible space, two signs commuting with that Hamiltonian satisfy the first row. An accessible purification of the Gibbs input changes that premise. This is an experimentally important distinction between a density matrix local to the tested system and a density matrix assigned to everything the observer can read.

## The history score under one swap

Keep the history study's family of binary tests, order-independent commuting final report bank, input and success condition fixed. Let $S,T$ be the two all-correct probabilities for lists differing by one adjacent swap. Their exact possible region over such experiments is

$$
 0\le S,T\le1,\qquad |\sqrt S-\sqrt T|\le 1/2.
$$

**Upper bound.** Purify or use the Hilbert–Schmidt vector $\sqrt\rho$. Stack all prefixes into a unit vector $x$. A common suffix, with all suffix outcomes kept in orthogonal slots, is an isometry. For each pair $s,t$ follow that suffix by projection onto the final reports matching the entire string. Call this linear map $F_{st}$. The same suffix and disjoint accepted reports imply $\sum_{st}\|F_{st}y\|^2\le\|y\|^2$ for every $y$. The two branches differ by $st(BA-AB)x/4$. Apply the reverse triangle inequality to the two stacks of successful vectors. This gives

$$
 |\sqrt S-\sqrt T|\le \|(BA-AB)x\|/4\le1/2 .
$$

Thus $|S-T|\le3/4$. The best assignment of match and mismatch to the two orders wins with probability $(1+|S-T|)/2$. This argument would fail for a different suffix or a record bank allowed to depend on the guessed order.

**Attainment.** Take $x=(|00\rangle+|11\rangle)/\sqrt2$, $A=Z\otimes I$, $B=X\otimes I$. The vectors $e_0=x,e_1=Ax,e_2=Bx,c=BAx$ are orthonormal and $ABx=-c$. The branches are $(e_0+s e_1+t e_2\pm st c)/4$. Measure in the orthonormal report basis
$$
 (e_0+s z e_1+t\bar z e_2+st c)/2,\qquad |z|=1 .
$$
The scores are $S=(1+\operatorname{Re}z)^2/4$ and $T=(\operatorname{Re}z)^2/4$. For $S\ge1/4$ choose $\operatorname{Re}z=2\sqrt S-1$ to reach the lower edge. Mix the point $(1/4,0)$ with $(0,0)$ to fill the remaining lower edge. Every diagonal point is available with commuting tests and correct or deliberately wrong reports. Mixing along vertical lines and exchanging the orders fills the region. Mixtures can be implemented by common block-diagonal tests and reports. For extra copies and their sensitivity to earlier disturbances, see [the independent copy calculation](ARROWS.md#how-much-can-a-copy-weaken-an-order-test).

Lean checks the stack estimate in [Swap](ModularTime/Swap.lean), the scalar consequence in [Copy](ModularTime/Copy.lean) and the report basis and amplitudes in [SwapWitness](ModularTime/SwapWitness.lean). The reduction of a history to these stacks and direct-sum mixing are the arguments above.

## The optimal order reader

Work first with a unit vector $x$. A mixed input can be purified for the upper bound. Write

$$
 a=Ax,\quad b=Bx,\quad w=(BA+AB)x/2,\quad c=(BA-AB)x/2,
 \qquad D_{st}=st x+t a+s b+w .
$$

The branches are $st(D_{st}\pm c)/4$. The two products preserve norm, so $\|w\|^2+\|c\|^2=1$. Orthogonality of the four sign patterns gives $\sum_{st}\|D_{st}\|^2=12+4\|w\|^2$.

Allow even a label-dependent reader. Write its outcome maps $M_{st,y}$, with $\sum_y M_{st,y}^\dagger M_{st,y}=I$. Square roots of effects suffice. A deterministic decision $\tau_y(s,t)=\pm1$ selects the order. At fixed measurement, some deterministic decision maximizes success. With $P$ the fair probability of a correct decision, direct expansion gives the exact identity

$$
\boxed{
32\sqrt3(P_\star-P)
 = 8\|w\|^2+
 \sum_{s,t,y}\| M_{st,y}D_{st}-\sqrt3\,\tau_y(s,t)M_{st,y}c\|^2 .}
$$

Indeed each correct branch has squared norm $\|MD+\tau Mc\|^2/16$. Multiply this by $16\sqrt3$ and add its residual square. The cross terms cancel, leaving $(1+\sqrt3)\|MD\|^2+(3+\sqrt3)\|Mc\|^2$. Sum and include the prior $1/2$. Thus no adaptive reader beats $P_\star$.

For the Bell input of the previous section, $w=0$. Use the fixed six effects and decoder
$$
 E_{i,\sigma}=\frac16|c+\sigma\sqrt3 e_i\rangle\langle c+\sigma\sqrt3 e_i|,
 \qquad \tau_{i,\sigma}(s,t)=\sigma\chi_i(s,t),
 \qquad (\chi_0,\chi_1,\chi_2)=(st,t,s).
$$
Here $i=0,1,2$ and $\sigma=\pm1$. Opposite signs cancel the cross terms and the six effects sum to the identity. Every residual vanishes. Physically the observer stores **one of six values**. After receiving the answers the observer uses that value to select the product of both signs, the second sign or the first sign, with a possible negation.

### Why all six are necessary

At equality the reader is fixed, $M_{st,y}=M_y$, and $w=0$. For each $y$,
$$
 \sum_i\chi_i(s,t)M_y e_i=\sqrt3\,\tau_y(s,t)M_y c.
$$
If $M_y c=0$, all four images vanish by inversion. Otherwise summing the four equations forces $\tau_y$ to be balanced, with two plus signs and two minus signs. Its only possibilities are the six patterns $\sigma\chi_j$. Inverting gives
$$
 M_y e_i=\sqrt3\,\sigma\,{\bf1}_{i=j}M_y c .
$$
Consequently $e_0,e_1,e_2$ are pairwise orthogonal by completeness. Also $\operatorname{Re}\langle c,x\rangle=0$, $\langle c,a\rangle=-\langle b,x\rangle$ and $\langle c,b\rangle=\langle a,x\rangle$. The coordinate formula makes $\langle c,x\rangle$ real, so all four vectors are orthonormal. For each $i$, the two sign classes have combined weight $1/3$ by $\|e_i\|=1$ and equal weight by the zero inner product with $c$. **Each class therefore has weight $1/6$** in the distribution $\|M_y c\|^2$. This proves the necessity for every input dimension and also fixes the grouped effects on the four-dimensional span.

The word “fixed” here is a hypothesis of the minimum record claim. The upper bound itself allowed the measurement to depend on both labels. A binary quantum decision after the labels needs only two possible final answers.

**Structure on the input support.** For any mixed optimum with a fixed reader, every unit vector in its support attains the same optimum. The positive operator $P_\star I-\text{success effect}$ has zero expectation and vanishes on the support. Let $J$ be its input support projection, meaning the projection onto $\operatorname{supp}\rho$. Polarization now gives $JAJ=JBJ=JBAJ=0$ and $(BA+AB)J=0$. Hence $J,AJ,BJ,BAJ$, viewed as isometries from that support, have orthogonal ranges. Their sum of ranges is invariant under $A,B$ by the involution and anticommutation relations. Mapping these four copies onto the Bell basis above tensored with the input support identifies the signs with $Z,X$ on one qubit, and the input with a Bell state times an auxiliary state. The outcome equations for every support vector fix the grouped effects compressed to this space by polarization. This identifies an internal representation. There was no assumption of spatially separated parties, so this is no certification of physical separation.

### Tolerance to finite error

Here is one sufficient dimension-independent threshold, with slack. Put $\delta=32\sqrt3(P_\star-P)$. For a fixed reader and **$\delta\le1/36$**, all six balanced decision patterns must still occur. This requires $P\ge P_\star-1/(1152\sqrt3)$, about $93.251\%$. This is a bound on a true probability. A measured frequency needs its own statistical uncertainty.

To check it, use the isometry $Vv=(M_yv)_y$. Let $f_i(y)$ be the coefficients of $\tau_y$ in the three patterns $\chi_i$, and $f_{\rm c}(y)$ its mean over the four labels. Parseval in the displayed identity gives
$$
 \|Ve_i-\sqrt3 f_i Vc\|\le\sqrt\delta/2,\qquad
 \|w\|\le\sqrt{\delta/8},\qquad
 \|f_{\rm c} Vc\|\le(\sqrt\delta/2+\sqrt{\delta/8})/\sqrt3\le\sqrt\delta/2.
$$
On unbalanced patterns $|f_{\rm c}|\ge1/2$ and $|f_i|\le1/2$. Thus their total $c$-weight is at most $\delta$. Write $p_i^\pm$ for the two balanced weights on axis $i$. The preceding inequalities imply
$$
 p_i^++p_i^-\ge(1-\sqrt\delta/2)^2/3-\delta/4,\qquad
 |p_i^+-p_i^-|\le
 \frac{|\operatorname{Re}\langle c,e_i\rangle|+\sqrt\delta/2}{\sqrt3}+\delta/2 .
$$
For distinct $i,j$, the two balanced components have disjoint support. Expanding their approximations gives $|\langle e_i,e_j\rangle|\le\sqrt\delta+\delta$ by Cauchy–Schwarz, including the unbalanced contribution $3\delta/4$. Since $c=BAx-w=w-ABx$, the real overlaps with $c$ are bounded by $\sqrt\delta+\delta+\sqrt{\delta/8}$. At $\delta=1/36$ the sum lower bound exceeds $0.273$ and the difference upper bound is below $0.213$. Monotonicity gives positive weight of each sign throughout. This estimate does not optimize the performance possible with only five values.

[Record](ModularTime/Record.lean) proves the Born identity, bound, equality criterion and minimum cardinality against arbitrary finite outcome maps, using [Delayed](ModularTime/Delayed.lean), [Six](ModularTime/Six.lean) and [Decoder](ModularTime/Decoder.lean). [SixWitness](ModularTime/SixWitness.lean) instantiates both involutions, a unit input, the six complete outcome maps and the decoder in four real coordinates. Real inner products suffice for the upper bound by taking real parts on a complex space. The complex support classification and tolerance estimate above are written arguments.

## One undisturbing test

If $\rho$ commutes with $A$, write it as a mixture of $A$ eigenvectors. Revealing the mixture index could only help. Relabel the sign so $Ax=x$ and exchange the names of the tests if needed. Then $w=P_+Bx,\ c=P_-Bx$ are orthogonal, and $x\perp c$. Set $p=\|c\|^2$. With a fixed measurement, write $c_y=M_yc,w_y=M_yw,x_y=M_yx$. The best classical decoder has bias $\beta=2P-1$ equal to the total variation distance of the two distributions.

For $s=-$ only the reverse order occurs, with probability $\|c_y\|^2/4$ at each $t$. For $s=+$ the forward and reverse vectors are $(x+t w+t c)/2$ and $(x+t w)/2$. Using $|u+v|+|u-v|=2\max(|u|,|v|)$ gives
$$
4\beta=\sum_y\left[\|c_y\|^2+
 \max\left(\left|\|c_y\|^2+2\operatorname{Re}\langle c_y,w_y\rangle\right|,
       |2\operatorname{Re}\langle c_y,x_y\rangle|\right)\right].
$$

Choose a root $\lambda$ in $[1/4,1/3]$ of
$$
 (1-\lambda)(T+1-2\lambda)^2=2T+1-\lambda,\qquad
 T=1+\sqrt{1+(1-\lambda)^2},\qquad R=\frac{T}{T+1-2\lambda}.
$$
The left side minus the right changes sign. Numerically $\lambda\approx0.2771234052$, $T\approx2.2339167603$ and $R\approx0.8336536969$. Any such root gives the sharp value by the two inequalities below.

**Upper bound.** Each summand is at most
$$
 T(\|c_y\|^2+\|w_y\|^2)+2\lambda\operatorname{Re}\langle c_y,w_y\rangle+R\|x_y\|^2 .
$$
For the positive and negative choices of the first argument, complete the square in $w_y$, using $(1-\lambda)^2=T(T-2)$ and $(1+\lambda)^2\le T^2$. For the other two choices complete both squares using $\lambda^2/T+1/R=T-1$. The sum of the cross terms vanishes. Thus $P\le1/2+(T+R)/8$.

**Attainment.** Take three coordinates. Put $d=1/\sqrt2$, $b=Rd$, $a=\sqrt{2\lambda b^2/(1-\lambda)}$ and
$$
 x=(0,d,-d),\quad c=(a,b,b),\quad
 w=((1-\lambda)a,-\lambda b,-\lambda b)/T .
$$
The three vectors are orthogonal and the root equation gives $\|w\|^2+\|c\|^2=1$. Let $A$ reflect normal to $c$. Let $B$ exchange $x$ with $w+c$ and act identically on the orthogonal complement. Measuring the three coordinates saturates the first positive square at coordinate zero and one of the other two at each remaining coordinate.

In fact two record values cannot attain this bound. Equality forces every nonzero outcome to be either of type $x_y=0,\ w_y=(1-\lambda)c_y/T$ or of type $x_y=\pm c_y/R,\ w_y=-\lambda c_y/T$. The negative first-argument choice is strictly suboptimal for $c_y\ne0$. Since $\langle c,w\rangle=0$ the first type has fraction $\lambda$ of $c$-weight. Since $\langle c,x\rangle=0$ the other two signs divide the rest equally. This also applies after the eigenvector reduction.

**Waiting to measure.** For $s=+$ the difference of the two subnormalized pure-state density matrices has trace norm $\sqrt{p(p+4\|x+t w\|^2)}/4$. This follows by diagonalizing their two-dimensional span and using $c\perp x,w$. For $s=-$ the norm is $p/4$. Half the sum is at most
$$
 \beta\le\frac{p+\sqrt{p(8-3p)}}4\le\frac{1+\sqrt5}4 .
$$
The first inequality averages the two square roots and the second holds by monotonicity on $[0,1]$. A $Z$ eigenvector and an $X$ test attain $p=1$. Measuring the positive and negative eigenspaces of each difference makes the trace-norm bound tight.

[Diagonal](ModularTime/Diagonal.lean) proves the pointwise dual inequality and existence of the root. [Eigen](ModularTime/Eigen.lean) proves the total variation bound from the two ordered tests on an eigenvector. [Mirror](ModularTime/Mirror.lean) and [Three](ModularTime/Three.lean) realize the matching three-dimensional example, including its test involutions and readout. The mixed-state reduction, necessity of three and adaptive comparison here are written proofs.

## Two undisturbing tests

Now suppose $[\rho,A]=[\rho,B]=0$. Put $C=(AB+BA)/2$. This Hermitian contraction commutes with both signs and with $\rho$. The forward branch density is $\rho(I+st C)(I+tB)/4$, from $Q_t A Q_t=t C Q_t$. The reverse exchanges $tB$ and $sA$. Subtracting gives
$$
 \Delta_{st}=\rho(tU+sV)/4,\qquad U=B-CA,\quad V=CB-A.
$$
Both $U,V$ square to $I-C^2$, and $(UV+VU)/2=C(I-C^2)$. The labels have equal probabilities in both orders by cyclicity of trace and the commutations.

For a fixed reader $\{E_y\}$, sum the four absolute differences as before. The result is
$$
 \beta=\frac12\sum_y\max\big(|\operatorname{Tr}E_y\rho U|,|\operatorname{Tr}E_y\rho V|\big)
 \le\frac12\operatorname{Tr}\rho\sqrt{I-C^2}.
$$
Both operators lie between $\pm\rho\sqrt{I-C^2}$. Measuring the sign of $U$ attains the bound. If the labels arrive first the optimal bias is instead
$$
 \frac12\sum_{s,t}\|\Delta_{st}\|_1
 =\operatorname{Tr}\rho\,\frac{\sqrt{1-C^2}}{2\sqrt2}
 \big(\sqrt{1+C}+\sqrt{1-C}\big)
 \le1/\sqrt2 .
$$
These are also exact formulas at fixed signs and commuting input. A maximally mixed qubit with $Z,X$ has $C=0$ and realizes both extrema. Discarding the spectator in the Bell experiment produces precisely this example. The two records can therefore have different order capacities even though every one-system input measurement has the same statistics. This calculation uses the spectral theorem and is a written proof.

### A disturbance witness with a margin for error

For a fixed reader put $P_1=1/2+(T+R)/8$. The success probability is affine in its input density and its effect is between $0$ and $I$. Since $\mathcal D_A(\rho)$ commutes with $A$,
$$
 \min\big\{D(\rho,\mathcal D_A\rho),D(\rho,\mathcal D_B\rho)\big\}\ge (P-P_1)_+,
 \qquad D(\rho,\sigma)=\|\rho-\sigma\|_1/2.
$$
Each distance equals one quarter of the trace norm of the corresponding sign commutator. If the actual accessible state is within distance $\eta$ of a state commuting with both signs, then $P\le3/4+\eta$. Two separate small commutators do not automatically supply that common nearby state. These inequalities also show why arbitrary outcome-dependent re-preparations or feeding the reader an order flag would invalidate the interpretation.

## What was known and how to falsify the comparison

* [Wu's binary order-dependence theorem](https://arxiv.org/pdf/2611.24604#page=4) concerns the total variation of the two **label** distributions optimized over inputs. The $1/4$ commutator factor is already present there. Our two calculations keep an additional quantum output or a fixed report and change the decision rule.
* [Ballester, Wehner and Winter](https://arxiv.org/abs/quant-ph/0608014), [Carmeli, Heinosaari and Toigo, Theorem 1](https://arxiv.org/pdf/1804.09693#page=5) and [the general guessing game](https://arxiv.org/abs/2107.11873) establish the delayed-information problem and the role of compatible optimal readers. A single reader can sometimes match a label-dependent one. The specific constants, six necessary response classes and change under undisturbing signs are the candidate contributions here.
* [The extended mean King problem](https://arxiv.org/abs/1310.2543) and [Pinske and Mølmer](https://arxiv.org/abs/2504.16170) study retrodiction and ancillary correlations. [Eid and Quintino](https://arxiv.org/abs/2602.12258) compare measurement discrimination with and without the resulting states. [Hayashi](https://arxiv.org/abs/2605.04571) studies identifiability of process direction from restricted projective data. Target, allowed input and side information must be matched before inferring priority.
* The repository's [exact history lemma](../../processed/observer-arrow/history/Exact.md), [redundant histories](https://arxiv.org/abs/1312.0331) and [Strasberg's records analysis](https://arxiv.org/abs/2610.09845) motivate asking what a copied record can establish. Redundancy, success in this game, thermodynamic dissipation and causal influence are independently testable properties.

**Concrete check.** Randomize the order independently, supply both labels in a single fixed-format message *after* sealing the record, and screen for apparatus leakage by replacing the output with a fixed state. On the Bell implementation the success controls are $50\%$ with labels alone, $75\%$ with a maximally mixed input and a suitable fixed qubit reader, $87.5\%$ with the best match flag, and $93.30\%$ with the six-valued reader. Use the same total number of attempted trials in every denominator. To disprove the theoretical upper bound requires an explicit violation under the stipulated instruments. An experimental excess should first trigger checks of the order switch, timing leaks, memory access, postselection and whether the maps really implement the Lüders rule.

No priority claim follows from failure to find an earlier solution. The numerical reader tests are in [the independent checks](verification/checks.py).

