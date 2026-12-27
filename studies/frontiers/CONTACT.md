# Can a fresh choice rule out a stationary clock?

**Some stationary explanations fail. Others survive every allowed choice, even after a long conversation.** Two observers each choose a private bit. They can tell a detector whether their choices differ by changing only the phase of a shared quantum excitation. Give a stationary explanation the very same opportunity to send a signal. Can it explain a perfect result?

## Why a new experiment?

In the [earlier comparison](PASSAGE.md) a substitute looking at only half the system lost information that a joint detector could see. The [independent question test](../../explainer/index.html#emergence/757) excluded devices that could send no message. Here the alternative gets a link too. We let it choose **any one common quantum contact**, with hidden memory. Its unmarked input must stay stationary under that contact. A success rate above **88.49%** rules out every such explanation in the model below. In fact, even preserving one occupation probability is impossible above the exact bound.

Stationary needs a reference. We test whether the **unmarked contact itself** leaves the source unchanged. Sharing an energy eigenvalue of some other Hamiltonian is a different requirement. An apparatus can act within a fixed energy level. A signal alone does not establish that a measurement created time.

## How to play

One excitation can be at Alice's end or Bob's, including a superposition of both. Two private registers contain independent fair bits chosen independently of the source, the contact and all hidden variables. Give each register access only to its own end.

1. For a 1, reverse the sign of the amplitude on that end. For a 0, leave it alone. Neither operation moves the excitation. These choices commute.
2. Connect the two ends through the same device on every trial. It receives no spare copy of either command. The link may move the excitation and need not be symmetric.
3. Let Bob's detector guess “different” if his end is occupied and “same” otherwise. Seal the guess before comparing the command records. Every trial counts.

This can be encoded as a fixed controlled operation with internal registers. A literal **replacement** of either bit must leave everything else at the input unchanged. A table sorted by a label that was already correlated with the source fails that test. The preparations and the order of the connections are assumptions to verify in a physical implementation.

The probability of finding the excitation at Bob's end on the unmarked input is $r$. The final probabilities for equal and different choices are $p$ and $q$. Either single flip acts like the sign change $Z$ of Bob's component up to an irrelevant overall sign. Two flips leave the original ray intact. The four pairs of commands thus reduce to two states and the success rate is $(1-p+q)/2$. Check both pairs within each class before pooling.

## The exact test of a stationary explanation

Form the number

$$
A(p,q)=\sqrt{p q}+\sqrt{(1-p)(1-q)}.
$$

If the contact is unknown, a stationary input can give exactly the two rates **if and only if**

$$
 |1-2p|\le A(p,q).
$$

This test can reject a pair of rates even when the average score alone cannot. Its sufficiency allows any common contact. Calibrating one particular interaction can impose stronger restrictions.

**Proof of necessity.** Include every hidden register, any purification of a mixed input and every discarded outcome. Write $x$ for the pure input, split into its Bob-occupied and Bob-empty parts. The overlap of $x$ and $Zx$ is $1-2r$. A common quantum channel can be described by an inner-product-preserving map on these amplitudes if all discarded registers are retained. Split the two output vectors into the yes and no detector subspaces. The triangle inequality and Cauchy–Schwarz on each subspace give $|1-2r|\le A(p,q)$. Stationarity implies $r=p$.

**Proof of sufficiency.** Use two modes in each detector subspace. Prepare $x$ with amplitudes $\sqrt p,\sqrt{1-p}$ along the first mode of the respective subspaces. Give the desired marked output $y$ amplitudes $\sqrt q,\sqrt{1-q}$, both times along a unit direction whose first coordinate is $(1-2p)/A(p,q)$. If the denominator is zero the required overlap is zero, so take the second mode. Thus $\langle x,y\rangle=\langle x,Zx\rangle$. Reflection in the hyperplane perpendicular to $Zx-y$ fixes $x$ and sends $Zx$ to $y$. Use identity when the two vectors coincide. This is one unitary contact, with a stationary pure input and one hidden bit. The hidden bit belongs to the device and never carries a separate command.

**Minimum change forced by the data.** Dropping stationarity gives the exact minimum of $|r-p|$ over all input states and common contacts,

$$
D_{\min}=\max\left(0,\frac{|1-2p|-A(p,q)}{2}\right).
$$

Indeed $r$ must lie between $(1-A)/2$ and $(1+A)/2$. Choose the closest point to $p$. A first reflection takes the input with occupation $r$ to one with occupation $p$. A second fixes this new vector and matches the marked output as before. Ideal rates $p=0,q=1$ force $r=1/2$. Thus the **unmarked** contact already changes the measured population by 50 percentage points. The phase choices reveal a capacity for change that the untouched source already has under this link.

[Born rule](../../explainer/index.html#proof/ClockNetwork.Intervene.born) · [Stationary region](../../explainer/index.html#proof/ClockNetwork.Intervene.stationary_region) · [Minimum change](../../explainer/index.html#proof/ClockNetwork.Intervene.drift_floor) · [Attainment](../../explainer/index.html#proof/ClockNetwork.Intervene.attain_drift)

## The best score and how to reach it

Let $t=1/\sqrt3$. Using $2\sqrt{xy}\le a x+y/a$ first with $a=1+2t$, then with $a=2t-1$, gives

$$
1-2r\le A(p,q)\le 1+4t+p-3q.
$$

Exchanging the two detector labels gives the reverse inequality for the contrast. If $|r-p|\le\delta$ then

$$
 |q-p|\le\frac{4\sqrt3}{9}+\frac{2\delta}{3}.
$$

At zero drift the best success is $1/2+2\sqrt3/9$, approximately 88.4900%. Take $p=(1-1/\sqrt3)/2$ and $x=(\sqrt p,\sqrt{1-p})$. The reflection $2|x\rangle\langle x|-I$ fixes $x$. On $Zx$ it gives $q=p(3-4p)^2$ and attains the bound. No hidden modes are needed at the maximum. If the pooled detector output must also be fair, $p+q=1$ gives $|q-p|\le1/\sqrt2$, hence at most 85.3554% success. Use the same construction at $p=(1-1/\sqrt2)/2$.

[Upper bound](../../explainer/index.html#proof/ClockNetwork.Intervene.occupation_bound) · [Sharp example](../../explainer/index.html#proof/ClockNetwork.Intervene.stationary_attains) · [Fair output](../../explainer/index.html#proof/ClockNetwork.Intervene.balanced) · [Fair optimum](../../explainer/index.html#proof/ClockNetwork.Intervene.balanced_attains)

## One experiment, two meanings of stationary

We can keep the hardware identical. In the order (Bob occupied, Alice occupied), take the balanced exchange $U=(I+iX)/\sqrt2$ where $X$ swaps the rails. Prepare $x=(-i,1)/\sqrt2$.

* **Require the state to stay fixed under this exchange.** The attainable score drops to **50%**. With $Z$ the sign change on Bob's rail, $UZU=Z$. If the two-rail state after $U$ equals the state before it, insert another $U$ before $Z$ without changing the prediction. The two exchanges cancel in the occupation test. Both choices give the original occupation, so the guesses are independent of the answer. This works for mixed states and entangled spectator systems. Merely fixing the incoming population is weaker.
* **Require the state to stay fixed under the two sites’ own energy.** Give the empty and occupied states at each site energies zero and one. The joint energies are $0,1,1,2$. The input and all outputs have energy one. Each sign is local. The exchange acts as identity on zero and two excitations. All gates and the detector conserve that energy. Yet $Ux$ is entirely at Alice and $UZx$ entirely at Bob. **Every answer is right.** The same preparation works for all four commands.

On the first test the ready input already fails stationarity with no intervention. On the second test the same input is exactly stationary. Turning on an exchange is an extra operation relative to the second Hamiltonian. Neither calculation derives the interaction sequence from a clock reading.

[Balanced exchange](../../explainer/index.html#proof/ClockNetwork.Intervene.exchange_perfect) · [Stationary under that link](../../explainer/index.html#proof/ClockNetwork.Intervene.stationary_exchange) · [Errors in the cancellation](../../explainer/index.html#proof/ClockNetwork.Intervene.echo_bound) · [Additive energy and four commands](../../explainer/index.html#proof/ClockNetwork.Intervene.Rails.static_success)

## Could a longer conversation always settle it?

**No.** Suppose that a fixed Hamiltonian $H$ describes everything we include, even internal memories. In a basis of energy eigenstates let $C$ delete just the entries of the density matrix between different energies. Keep all coherences inside each energy level. This operation, called pinching, produces a stationary state on the same space. Give both accounts the identical settings, instruments, contacts and readout. Here are sufficient conditions for the comparison.

1. The alternative preparation $C(\rho)$ is allowed. Pinching keeps energy populations and independent command registers of a common energy. It can change purity or correlate separately prepared coherent subsystems. A restriction excluding it needs a different argument.
2. On each outcome, the operation $B$ obeys $CB=CBC$. In words, coherence across energies cannot affect any output inside a single energy level. This must hold on each branch including the outcome records. A simple sufficient condition is that each Kraus operator in that branch shifts energy by a fixed amount. Then $BC=CB$ as well.
3. The final test uses only entries within equal energies. The same restrictions apply to all controls, records and external references included in the comparison.

For **every** allowed experiment, use the **same** source $C(\rho)$. Evolving freely under $H$ multiplies the $ij$ entry of a state by $e^{it(E_j-E_i)}$. Pinching removes all dependence on this duration. Each branch passes the same energy blocks to the next branch, including the branch's probability. Induct on the list of outcomes, letting private settings depend on earlier messages. All probabilities agree, even if we **set every free wait to zero** in the replacement. If $BC=CB$, every branch on that replacement is itself stationary between operations. Recording the outcomes did not require an initial table of guesses correlated with the commands.

This rules out extracting those free waits from such a conversation. The network still specifies which answer can depend on which earlier question. A relative clock reading can vary, and performing an operation can change a record. The proof leaves that order in place. The symmetry assumption is substantive. For example, the local occupation detector need not commute with the generator of the exchange.

[State validity](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.cut_state) · [Private registers](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.fresh) · [One preparation](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.one_source) · [Every branch](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.all_records_fixed) · [Removing waits](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.erase_waits)

## What if the apparatus can see across energies?

On a fully calibrated finite apparatus there is a complete check. On separate, identically prepared samples, measure the population of each energy basis vector. For each pair $i,j$ with equal energy, also measure the projections onto $(|i\rangle+|j\rangle)/\sqrt2$ and $(|i\rangle+i|j\rangle)/\sqrt2$. Together with the populations these give the real and imaginary parts of every entry inside a level. All these tests conserve $H$.

A stationary candidate must have zero entries between different energies. Therefore **the only possible candidate is $C(\rho)$**. Check that it satisfies the preparation rules. Now predict the remaining data, even from interventions that do see coherence between energies. If any prediction disagrees, all stationary inputs for that calibrated setup fail. If every prediction agrees and the preparation is allowed, it is a witness of compatibility. Unknown couplings, inaccessible modes or finite measurement uncertainty require separate bounds.

[Calibration proof](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.unique_candidate) · [Complete test](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.stationary_iff)

## Precedents and proof scope

The local phase choices, one-particle interference and parity task have a clear precedent in [Del Santo and Dakić](https://arxiv.org/abs/1706.08144) and [the one-photon experiment](https://arxiv.org/abs/1802.05102). Those works do not supply experimental data for our stationarity test. An unread binary measurement averages doing nothing and flipping the sign. Its change in final probability therefore equals half this contrast, connecting the task to [Schild and Emary’s quantum witness](https://arxiv.org/abs/1507.05328). Their unrestricted binary bound allows a larger contrast. The new hypothesis here compares the very same occupation before and after the unmarked contact.

The two-vector argument is related to [Chefles, Jozsa and Winter, Lemma 1](https://arxiv.org/pdf/quant-ph/0307227). The attaining operation is one step of [amplitude amplification](https://arxiv.org/abs/quant-ph/0005055). The exact compatibility, attainable drift and stationary score under this combination of constraints are candidates for comparison. No priority claim is made.

Removing inaccessible coherences uses standard symmetry results. See [Bartlett, Rudolph and Spekkens](https://arxiv.org/abs/quant-ph/0610030) on reference frames, [Marvian and Spekkens](https://arxiv.org/abs/1312.0680) on preserved modes and [Theurer et al., Definition 3](https://arxiv.org/pdf/1806.07332) on operations that cannot detect coherence. We use the latter condition with whole energy blocks on individual branches. The transcript and calibration arguments above are deductions and formal checks of these ideas.

Lean checks finite amplitudes under a common isometry, the scalar optimization and explicit reflections. Using those amplitudes for a general finite quantum channel requires the standard purification and isometric dilation arguments. Trusted input support, independent choices and identified detector projectors are physical assumptions.

* [Independent commands and one common interaction](../../explainer/index.html#source/studies/formal/ClockInterveneBorn.lean)
* [Scalar bounds](../../explainer/index.html#source/studies/formal/ClockInterveneBounds.lean)
* [Reversible reflections](../../explainer/index.html#source/studies/formal/ClockInterveneReflect.lean)
* [Exact region](../../explainer/index.html#source/studies/formal/ClockInterveneRegion.lean)
* [Optimal scores and drift](../../explainer/index.html#source/studies/formal/ClockInterveneSharp.lean)
* [The same balanced link for both hypotheses](../../explainer/index.html#source/studies/formal/ClockInterveneExchange.lean)
* [Two sites with the same energy gap](../../explainer/index.html#source/studies/formal/ClockInterveneRails.lean)
* [Pinching a finite state](../../explainer/index.html#source/studies/formal/ClockInterveneSector.lean)
* [A common source for all adaptive tests](../../explainer/index.html#source/studies/formal/ClockInterveneTranscript.lean)
* [Removing the free waits](../../explainer/index.html#source/studies/formal/ClockInterveneWait.lean)
* [The only stationary candidate after calibration](../../explainer/index.html#source/studies/formal/ClockInterveneCalibration.lean)
