# Can all the first records be made somewhere else?

[Study 26](README.md) · [Two sharp questions](Separated.md) · [A calibrated signal](Tag.md) · [Inventory](lean.tsv)

**There is exactly one obstruction under the following rules.** Ignore the answer. Does the state left on the visible system depend on the chosen command? If it does, a conserving binary question can detect this dependence. If it does not, a single pure stationary source and a reader operating entirely on its hidden half can reproduce the whole visible experiment. This includes interference between distinct commands, even in the presence of an arbitrary further visible question.

## What counts as an explanation

A fixed source $R$ and a choice $s$ give resolved matrices $K_{si}$ with $\sum_i K_{si}^\dagger K_{si}=I$. All indices of the operation are retained coherently in the answer $i$. The setting too can be retained coherently. This specifies more than a collection of outcome probabilities or even quantum channels. Relative phases of different implementations matter.

A competing explanation uses one source $S$ on the visible system and a hidden register. The same setting selects a complete family $W_{si}$ on the hidden register **alone**. The hidden register is discarded. The visible system and every record are available for inspection. We require the following equality for every $s,t,i,j$ and every pair of visible matrices $A,C$.
$$
 \operatorname{tr}_{\rm hid}[(A\otimes W_{si})S(C\otimes W_{tj})^\dagger]
 = A K_{si} R K_{tj}^\dagger C^\dagger .
$$
The two operators in each tensor product act on separate systems. Neither site needs to receive a signal from the other. The hidden instrument may depend on $s$. It may use a neutral pointer in a ready state, a stronger allowance than [a single sharp reading](Unseen.md).

## Criterion and construction

Write $B_s=\sum_i K_{si}R K_{si}^\dagger$. An explanation with visible source marginal $B$ exists **if and only if $B_s=B$ for every setting**. If the resident knows that doing nothing is one of the settings, this fixes $B=R$. Without that calibration, even a family that always replaces $R$ by the same different density can pass. A single setting always passes with a free marginal.

Necessity uses only $A=C=I$, $s=t$ and $i=j$. Sum over $i$, cycle the hidden matrices under the partial trace, and use completeness. What remains is $\operatorname{tr}_{\rm hid} S$. This works for arbitrary mixed sources and every finite hidden dimension.

For sufficiency use a hidden copy and the vector $|\sqrt B\rangle$ with matrix entries as coefficients. For each setting stack the matrices $(K_{si}\sqrt R)^\dagger$ vertically. Their Gram matrix is $B$. A copy of $\sqrt B$ in a single ready row has the same Gram matrix. The [unitary extension theorem](formal/OrderFactor.lean) gives complete matrices $N_{si}$ with
$$
 N_{si}\sqrt B=(K_{si}\sqrt R)^\dagger.
$$
Take $W_{si}=\overline{N_{si}}$. Then $(A\otimes W_{si})|\sqrt B\rangle=|AK_{si}\sqrt R\rangle$. This gives every required block at once. No inverse is needed, even when the rank changes.

Suppose a family of Hermitian charges commutes with $R$ and every resolved matrix. The extension preserves each charge. The same pure source lies in the kernel of every $H\otimes I-I\otimes H^{\mathsf T}$. The hidden operations can be realized by unitaries conserving $H^{\mathsf T}$ with the answer pointer neutral. The construction places no commutativity requirement between different charges.

The usual bipartite steering question asks for the conditional densities with $s=t,i=j$. The Gisin–Hughston–Jozsa–Wootters construction uses a purification of their common sum. [Review and explicit construction, Appendix A](https://link.aps.org/pdf/10.1103/PhysRevLett.125.050404#page=6). Here the target includes specified off-diagonal blocks, and the proof also supplies a unitary realization respecting the charges.

## One test when the condition fails

Let $P=B_s$ and $Q=B_t$ be different. Use the yes effect $E=(I+P-Q)/2$, which commutes with every common charge above. The difference in yes probabilities is $\|P-Q\|_{\rm HS}^2/2$, where the squared norm is the sum of squared absolute entries. Any single setting-independent prediction misses at least one of the two probabilities by $\|P-Q\|_{\rm HS}^2/4$ or more. This is a test tailored to the candidate states. Estimating a nonzero difference requires appropriate data.

Establishing independent access to the command, the fixed source and the isolation of the hidden reader is essential. A source allowed to contain a record correlated with the command can evade this comparison. Conversely the construction supplies possible local equipment. It gives no derivation of the physical availability of that equipment from stationarity.

## Verification

* [Partial trace and necessity](formal/RemoteMarginal.lean), [conjugate instrument](formal/RemoteMirror.lean), [Gram factorization](formal/RemoteFactor.lean) and [coherent blocks](formal/RemoteCross.lean).
* [Conserving realization](formal/RemoteStationary.lean), [the equivalences](formal/RemoteDecision.lean) and [the witness and error bound](formal/RemoteSignal.lean).
* [Numerical check](checks/remote_instruments.py) builds the hidden matrices independently by solving on the support and completing the null space in each charge sector. It checks eight families including singular inputs, changes of rank, phases across commands and a calibrated idle setting.
