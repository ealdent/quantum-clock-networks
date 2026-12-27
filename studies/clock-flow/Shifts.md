# A detectable shift with no detectable choice of clock

[Study 26](README.md) · [Repeated question](Repeat.md) · [Coherent bypass](Bypass.md) · [Entire final state](Twins.md) · [Proof inventory](lean.tsv)

**A resident can detect a shift with certainty and still have no experiment in the model that tells which of the two clocks moved.** In the example below the first unread measurement and the proposed shift each leave the original stationary density unchanged. The evidence is entirely in the correlations. The measurement schedule and controls are physical assumptions in the transition hypothesis.

## Two clocks

Consider two finite systems with energy levels $s_i$ and $r_a$. The conserved total is diagonal with entries $s_i+r_a$. The initial density $W$ commutes with that total. A candidate shift of the first clock applies phases $\exp(it s_i)$ and an opposite shift of the other applies $\exp(-it r_a)$. We use a plus sign for the first shift by convention. The parameter $t$ labels hypotheses. No one has to measure it with an outside clock.

**Which shift happened?** The ratio of the two operations is the global phase function $\exp(it(s_i+r_a))$. All fixed-use experiments of [the repeated-question model](Repeat.md) therefore have identical final densities for the two operations. Even an apparatus with [coherent bypass](Bypass.md) cannot distinguish them exactly when this global phase is one on each occupied sector. This always holds under the constraint $H_{\rm total}W=0$.

**Was there a relative shift?** Comparing the first operation with identity is different. Some fixed-use experiment sees a difference exactly when there are labels $(i,a),(k,b)$ with
$$
 s_i-s_k=r_b-r_a,\qquad
 W_{kb,kb}>0,\qquad
 e^{it s_i}\ne e^{it s_k}.
$$
The reference must have a compensating gap. If its energy is constant, no test in this class succeeds. Occupation of just one endpoint suffices because the allowed controls include every sharp question within a sector. This last assumption is substantial.

## Why the test works for arbitrary diagonal charges

Let $u_i$ be phases and $R$ a stationary density. Let $i\sim j$ mean equality of every charge. In the [linear criterion](Repeat.md#exact-test), an allowed matrix $B$ can have nonzero entries only at $i\sim j$, and any matrix unit there is allowed in the linear span. Thus
$$
 [\operatorname{diag}(u),B]R=0\quad\text{for all }B
 \quad\Longleftrightarrow\quad
 u_i=u_j\quad\text{whenever } i\sim j,\ R_{jj}>0 .
$$
Positivity makes a nonzero row equivalent to positive diagonal weight. With a coherent choice of the number of uses, equality of two phase arrays requires equality at every index in every occupied sector. With **only the original state** and no preparation, a shift preserves $R$ precisely when $u_i=u_j$ on each nonzero matrix entry $R_{ij}$. This weaker test misses every diagonal input.

## The optimum for one occupied label

Take $R=|j\rangle\langle j|$. For any permitted sharp question $P$ let $J=2P-I$. Its mismatch probability is
$$
 m(P)=\sum_{i\sim j}|J_{ij}|^2\,\left|\frac{u_i-u_j}{2}\right|^2 .
$$
The weights sum to one by unitarity of $J$. Choose a label $i$ maximizing the squared chord in this formula and let $S_{ij}$ exchange those two basis vectors. The question $P=(I+S_{ij})/2$ attains that maximum. This optimizes the repeated sharp comparison on the stated basis input. More general protocols can have different optimal probabilities.

In this case the question has to contribute. Every first sharp measurement that leaves the basis input unchanged when its answer is ignored gives zero mismatch. An unread projection measurement preserves a density precisely when the projection commutes with it.

## The half-period example

Use levels $(0,1)$ on the first system and $(0,-1)$ on the second. On the total-zero sector spanned by $|00\rangle,|11\rangle$, both candidate shifts at $t=\pi$ act as $\operatorname{diag}(1,-1)$. Ask whether the pair is symmetric under exchanging these two basis labels. In that sector this is the question with yes vector $(|00\rangle+|11\rangle)/\sqrt2$. The shift interchanges its yes and no directions.

| Input | Shift preserves input | Unread first question preserves input | Mismatch with shift | Mismatch with identity |
| --- | --- | --- | ---: | ---: |
| $|00\rangle$ | Yes | No | 1 | 0 |
| Equal mixture of $|00\rangle,|11\rangle$ | Yes | Yes | 1 | 0 |

For the mixture, keeping the answer gives the resident information even though the average system state stays fixed. The two stored answers and their correlations are part of a larger description. The theorem does **not** say that one can write a fresh memory and leave the whole enlarged state, including an initially blank memory, unchanged.

For either input a single conserving effect on the same state also has probability one. In fact that effect, the squared difference of two projections, reproduces the comparison on **every** density. In the transition hypothesis the question is fixed and a proposed operation occupies a slot. The one-effect interpretation instead uses the proposed matrix when defining the observable. Deciding physically which access conditions hold is separate from checking these equalities.

## Verification

* [Sector entries](formal/ShiftSector.lean), [linear tests](formal/ShiftTest.lean), [population and phase criterion](formal/ShiftOccupancy.lean), [compensating gaps](formal/ShiftMatching.lean), [opposite shifts](formal/ShiftMirror.lean) and [zero sector](formal/ShiftZero.lean).
* [Exchange question](formal/ShiftSwap.lean), [two-label probability](formal/ShiftHalf.lean), [column average](formal/ShiftColumn.lean) and [exact maximum](formal/ShiftMaximum.lean).
* [Undisturbed inputs](formal/ShiftQuiet.lean), [two-clock construction](formal/ShiftTwo.lean), [stationary mixture](formal/ShiftMixture.lean) and [certainty with unchanged averages](formal/ShiftSteady.lean).
* [Independent numerical checks](checks/clock_shifts.py) compare 570 sharp questions with the proven maximum for clocks with two, three and five levels.
