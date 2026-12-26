# Can a fresh choice rule out a stationary clock?

**Yes for a specified physical change. The wider question of passage remains open.** Two observers each choose a private bit. They can tell a detector whether their choices differ by changing only the phase of a shared quantum excitation. Give a stationary explanation the very same opportunity to send a signal. Can it explain a perfect result?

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

## Precedents and proof scope

The local phase choices, one-particle interference and parity task have a clear precedent in [Del Santo and Dakić](https://arxiv.org/abs/1706.08144) and [the one-photon experiment](https://arxiv.org/abs/1802.05102). Those works do not supply experimental data for our stationarity test. An unread binary measurement averages doing nothing and flipping the sign. Its change in final probability therefore equals half this contrast, connecting the task to [Schild and Emary’s quantum witness](https://arxiv.org/abs/1507.05328). Their unrestricted binary bound allows a larger contrast. The new hypothesis here compares the very same occupation before and after the unmarked contact.

The two-vector argument is related to [Chefles, Jozsa and Winter, Lemma 1](https://arxiv.org/pdf/quant-ph/0307227). The attaining operation is one step of [amplitude amplification](https://arxiv.org/abs/quant-ph/0005055). The exact compatibility, attainable drift and stationary score under this combination of constraints are candidates for comparison. No priority claim is made.

Lean checks finite amplitudes under a common isometry, the scalar optimization and explicit reflections. Using those amplitudes for a general finite quantum channel requires the standard purification and isometric dilation arguments. Trusted input support, independent choices and identified detector projectors are physical assumptions.

* [Independent commands and one common interaction](../../explainer/index.html#source/studies/formal/ClockInterveneBorn.lean)
* [Scalar bounds](../../explainer/index.html#source/studies/formal/ClockInterveneBounds.lean)
* [Reversible reflections](../../explainer/index.html#source/studies/formal/ClockInterveneReflect.lean)
* [Exact region](../../explainer/index.html#source/studies/formal/ClockInterveneRegion.lean)
* [Optimal scores and drift](../../explainer/index.html#source/studies/formal/ClockInterveneSharp.lean)
