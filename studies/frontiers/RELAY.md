# Can two observers rule out a stationary clock?

**Yes if the reported device must stay stationary. No if it need only start stationary.** A simple check on the answers succeeds on every trial in the target model. Every stationary state of the same device passes exactly half the time. This includes excited states, mixtures and hidden preparations chosen separately for each pair of questions. The device is allowed to pass a message.

## The experiment in ordinary language

A small device can send a bit in either direction. Lina and Max each set a private switch to zero or one. The bits are chosen independently of each other and of the apparatus. Neither observer knows which way the message will go. Each writes down an answer. In the model the sender writes zero and the receiver writes the bit that was sent. A third observer, Bob, reads a bit that identifies the sender in this setting.

* **If both set zero**, the answers should agree. If both set one, the answers should differ. Bob is unnecessary for these trials.
* **If their settings differ**, Bob tells us which switch to check. If he reports zero, use Lina's switch. Otherwise use Max's. Again the two answers should differ exactly when that switch was set to one.

For example, Lina sets one and Max sets zero. Bob reports zero. We expect answers zero and one. If Bob reports one instead, we expect two zeros. We score the parity of the answers. No trial is thrown away.

This is a new question about the [stationary nine-qubit example](../../explainer/index.html#emergence/753). Previously, two of the nine qubits already contained the questions. Reading them could produce the right correlations. Here the observers bring their own independent bits. **Compare the answers with those actual choices**, never with a label found in the device. The original [62% prediction](../../explainer/index.html#emergence/755) concerned a different bet about two detectors.

## What the result excludes

Keep [the exact Hamiltonian](../../explainer/index.html#emergence/754) and the same answer measurements. A stationary reported state is a density matrix $\rho$ of the nine qubits with $[H,\rho]=0$ just before readout. This holds, for example, if a stationary device receives only operations commuting with its Hamiltonian. More generally a stationary larger system gives such a marginal if the final Hamiltonian splits into device plus memory with no residual interaction.

We can grant the alternative any preparation or communication it wants and even let it pick a different stationary output for each pair of questions. Its probability still misses by **50 percentage points for each pair**. The earlier [no-message result](../../explainer/index.html#emergence/757) needed isolation. This proof uses the specified Hamiltonian in its place.

A stationary initial state followed by an operation that drives it out of stationarity escapes this particular test. A changed Hamiltonian, an ongoing coupling to an unread memory, a new detector, or a clock used to filter trials can likewise change the problem. The test concerns this physical law and these records. It cannot establish that a measurement starts time.

[What counts as a hit](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.question_rule) · [Target](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.target_hit) · [Stationary rate](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.stationary_half) · [Separation](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.half_gap)

## Can the same device attain both results?

Yes, by changing its preparation. Both experiments use the same nine qubits, all nine original Hamiltonian terms and the same final detector settings. Each observer has the same choice of two operations. A zero does nothing. A one flips the corresponding question qubit and changes a sign controlled by the route and the opposite answer qubit. The sign is negative for Lina's operation when the route is zero and the second answer site is one. For Max the corresponding condition is route one and first answer site one. The contacts touch three sites each. Both operations are reversible, commute with each other and conserve the full Hamiltonian. They could be controlled by separate private registers with degenerate energies. The coupling to the opposite answer is part of the apparatus.

To describe the two preparations, use the coordinates after removing the signs. Leave seven qubits in uniform superposition. The two remaining qubits hold the variable question labels. In the original basis the amplitude is

$$
 \psi_f(x)=(-1)^{\phi(x)}f(x_1,x_2)/\sqrt{128}.
$$

On these coordinates the Hamiltonian acts as $I-(X_1+X_2)/2$ where the two flips are on the question sites. The independent commands add $(i,j)$ to the labels modulo two. At fixed labels the previous route calculation applies. Distinct labels are orthogonal, so when we ignore them we add their probabilities. We also sum every internal prediction and tick. Write $T_{ij}$ for the earlier four-output distribution with both internal coins fair, giving visibility $3/4$.

* **Ready preparation.** Begin with labels $|00\rangle$. Every pair of commands gives exactly $T_{ij}$. This source already fails stationarity when both commands are zero.
* **Stationary preparation.** Begin with $(|00\rangle-|11\rangle)/\sqrt2$. The two flip terms cancel, giving energy one. After any commands the output is still stationary. Its entire table is $(T_{ij}+T_{\bar i\bar j})/2$, where the bars mean both private bits are reversed.

Every event in the stationary table differs from its target probability by at most one half. The parity test attains that difference. Thus **one half is the exact minimum worst-case error** in total variation across settings. This holds for the four outputs consisting of two answers, Bob and Charlie, including both detector choices. It does not cover adding arbitrary measurements of the private apparatus. This example also explains why the result needs the full stationary-state condition. An energy-one superposition can be stationary even though each of its two label components, taken alone, is not.

[Physical controls](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.pulse_action) · [Conservation](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.pulse_commutes) · [Ready input](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.ready_table) · [Stationary input](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.tied_stationary) · [Same probabilities by two routes](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.physical_table) · [Sharp error](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.best_radius)

## Does reading the internal clock make a difference?

Start again in the original lowest-energy state, the unique ground state. Leave both private questions independent. This time an observer can measure the actual clock bit $K$ before sending the questions. From then on, each step must preserve the device's energy. A memory may remember which result occurred. It cannot donate additional excitation. We ask how often the parity check passes.

* **Leave the clock alone.** Every permitted follow-up gives 50%.
* **Read it and disregard the answer.** The device has gained energy. Its state is still stationary and the score stays at 50%.
* **Use the answer.** Both results count. A simple correction and three local operations reach **85.3553%**. No follow-up respecting the stated restriction can do better. The exact value is $1/2+\sqrt2/4$.

This identifies a real role for a reading. It can supply a usable phase when the apparatus acts on the result. The measurement here is an intervention. The physical clock bit does not commute with the Hamiltonian. Supplying this sharp read as a free starting operation would hide a resource.

[One-read bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.one_read) · [Discarded answer](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.discarded_read) · [Both outcomes counted](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.one_optimum) · [No feedback](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.no_feedback)

### What the observer does

Write $g$ for the ground state. For five of the sites, including $K$, the signed flip $S_i$ commutes with $H$ and $Z_i g$ has energy one. Here $Z_i$ changes the sign when that physical bit is one. The two conditional states after a standard binary reading of $K$ are

$$
 (g+Z_Kg)/\sqrt2,\qquad (g-Z_Kg)/\sqrt2 .
$$

Each has probability one half. Ignoring the bit cancels the cross terms, giving an equal mixture of the two energies. Acting on the second outcome with $S_K$ instead aligns the two states. The observer can now move the excitation from $K$ to $B$, then to $X_1$, and split it equally between $X_1$ and $X_2$. The state before the questions is

$$
 g/\sqrt2+(Z_{X_1}g+Z_{X_2}g)/2 .
$$

The observer now uses the same private controls as before. Each transfer is an extra allowed gate on the union of two original neighborhoods. It touches at most five of the nine sites. The first correction may also access the one-bit outcome. No global change of basis is performed in the experiment.

An explicit family of gates on sites $m,n$ and their neighbors is

$$
 aS_m+bS_n+cZ_mZ_n(I-S_mS_n),\quad
 a+b=1,\quad c^2=ab .
$$

Take $a=b=c=1/2$ to exchange the two single excitations. For a balanced split take $b-a=1/\sqrt2$ and $2c=1/\sqrt2$. These real-coefficient operators are self-adjoint involutions and conserve the full Hamiltonian. Lean checks their action on outside sites as well as on the states used.

[Energy law](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.dial_H) · [Gate conservation](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.conserved_pair) · [Locality](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.one_read_contacts) · [Gate sizes](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.count_contacts) · [Actual packet](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.implemented)

### Why one reading cannot do better

The post-measurement states have support only at energies zero and one. This remains true on each branch of any follow-up whose Kraus operators commute with $H$. Let $O_e=X_{A_1}X_{A_2} X_B^e$. Its expectation within either energy vanishes by the commutator calculation below. The part of $O_e g$ at energy one is exactly

$$
 \frac{Z_{X_1}+(-1)^e Z_{X_2}}2\,g .
$$

Its norm is $1/\sqrt2$. To see why nothing else contributes, the remaining terms are multiples of $Z_{X_i}Z_Dg$. For any energy-one vector $u$, the lowering operation $Z_{X_i}(I-S_{X_i})u$ lies in the ground space. But $Z_Dg$ is orthogonal to that space. Moving the signed flip from one side of the inner product to the other shows $\langle Z_{X_i}Z_Dg,u\rangle=0$.

If the weights of the two energies on a branch are $p_0,p_1$, the magnitude of the cross term is at most $2\sqrt{p_0p_1}/\sqrt2$, hence at most $(p_0+p_1)/\sqrt2$. Summing all branches proves the bound. It includes all energy-one excitations of the original device, even those outside the two logical labels.

[Exact projection](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.projected) · [All 512 dimensions](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.one_bound) · [Mixtures](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.one_bound_sum)

## Can a stationary device ever give a perfect response?

**Yes, if it only has to start stationary.** That is the difference between two statements that are easy to confuse. A perfect response excludes every stationary **report** under the specified law. It does not exclude a stationary **preparation** on which the observer is allowed to act. Here is an explicit example with no change of Hamiltonian, and no correlation with the fresh private questions.

Start with one excitation in the state

$$
 (Z_Kg + Z_{X_1}g)/\sqrt2 .
$$

Both terms have energy one. This is a stationary pure state. Read the clock bit $K$ once and transfer that coordinate through $B$ to $X_2$. The two possible results leave the two question labels at $00$ and $11$, each with probability one half. In the second case flip both labels with the conserving controls. Both branches give the same ready state up to phase. Only now do the two observers need to supply their independent private bits. **Every later device measurement** agrees with the ready preparation, including the entire target table. The reported device state has left stationarity.

From the original ground state one sharp reading is insufficient. Two readings of the same bit suffice. Transfer the first aligned result to the first question slot. This restores the clock's signed flip to its positive eigenstate. Read again and transfer the second result to the other slot. All four pairs have weight one quarter. They all give the ready state. The contacts between readings matter. Simply measuring the same sharp bit twice in succession would repeat the first answer.

[One stationary input](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.correlated_state) · [Exact output](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.full_output) · [Failure of final stationarity](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.not_stationary_after) · [Two reads](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.two_perfect) · [No trials lost](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.each_weight)

## Is recording a tick necessary?

**No for these outgoing device states.** Replace the sharp reading and its feedback by the reversible operation $(Z_K+S_K)/\sqrt2$ on the clock neighborhood. It produces no measurement result. For the ground input, use the same transfer and balanced split afterwards. For the excited input use the transfer to the second label and one conserving sign correction on the two label neighborhoods. In both cases the final density matrix on the device is identical to the one after measurement and feedback. The alternative also draws on an operation that breaks energy symmetry. The two implementations differ if we inspect a separate record of the measurement.

This is a test of a claim about **necessity**. Any prediction using only the outgoing device, even a sequence of later tests, must agree when the outgoing states agree. A record may matter to a particular observer. The signal in this experiment gives no reason to require a permanent recorded event.

[Ground comparison](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.same_ground_output) · [Excited comparison](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.same_excited_output) · [What the rotation costs](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.turn_cost)

### Could a closed stationary observer supply the read for free?

An independent meter in a stationary state cannot do so using only measurements commuting with the total additive energy. Consider two calibration states $(g\pm Z_Kg)/\sqrt2$. The clock bit is definite, and opposite, in these states. A conserving effect has zero matrix elements between energies zero and one. A stationary meter has no coherence between distinct energies to compensate. Both preparations therefore give identical detector statistics. Every such reader misses by at least **50 percentage points** on one of the two calibrations. A fair coin attains the error. The final answer measurements also need justification if the same symmetry restriction applies to all hardware.

We can allow the notebook to be entangled with the nine qubits. If the whole state is stationary, the Hamiltonian splits into device plus notebook at readout, and each notebook event commutes with its energy, the parity pass probability is exactly half the weight of that event. To prove it, resolve the notebook into energy blocks. Each block retained by a stable test commutes with the device Hamiltonian. Apply the commutator identity to each one. Thus even pre-existing correlations with a stable notebook cannot fake this success. A clock reading that can change under its Hamiltonian falls outside this argument.

[Meter calibration](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.calibration_floor) · [Stable records](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.stable_record) · [Whole system](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.whole_chance)

## Why every stationary state loses half the trials

Write $X_s$ for the Pauli flip on site $s$. Measuring it gives a bit, with zero for the $+1$ eigenvalue. Let $i,j$ be the independent questions and $b$ Bob's bit. The two answers are the $X$ readings on $A_1,A_2$. Bob reads $X_B$ in this setting. Their product tests agreement. Including Bob only when the questions differ gives the acceptance projector

$$
 F_{ij}=\frac{I+(-1)^i X_{A_1} X_{A_2} X_B^{i\oplus j}}2 .
$$

The target has answers $(0,i)$ for $b=0$ and $(j,0)$ for $b=1$. The key result is that both Pauli products in this check have expectation zero for every stationary density matrix. It is enough to write each product as $HM-MH$. Cyclicity of the trace then gives $\operatorname{tr}(\rho[H,M])=\operatorname{tr}([\rho,H]M)=0$. This includes arbitrary coherence between states of the same energy.

### How to verify the commutator

Remove the signs of the original Hamiltonian by conjugating with the diagonal matrix $V$ of signs of the [Boolean polynomial](../../explainer/index.html#emergence/754). Only the route flip is guarded. Fix a route value $d$ and let $P_d$ project onto it. Call the corresponding question site $s$, equal to $X_1$ for route zero and $X_2$ for route one. The subscript names a site here. Conjugating $P_d X_{A_1} X_{A_2} X_B^e$ by $V$ introduces just the factors $Z_s$ and $(-1)^{de}$.

On the four coordinates route, two answers and witness, write $L$ for twice the unsigned Hamiltonian. Each ordinary term is identity minus a flip. The route flip is enabled only when the other three bits are zero. Relabel the chosen route as zero. Put $C=P_0 X_{A_1} X_{A_2}$ on these coordinates. The [integer certificate](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.certificate) supplies two $16\times16$ matrices $U,W$ with

$$
 [L,U]+2W=57528 C,\qquad [L,W]+2U=0.
$$

On $s$ and these four coordinates take $Z_s U+Z_s X_s W$, with tensor products implicit. The question term of the Hamiltonian is $(I-X_s)/2$. Taking the commutator gives $28764 Z_s C$. The optional Bob flip commutes with the unsigned Hamiltonian. Restore the sign, conjugate back and sum over the two routes. This is an exact calculation with integers, valid without estimating eigenvalues or numerical tolerances.

[Full operator identity](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.identity) · [Trace argument](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.zero_route) · [Two parity observables](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.zero_strings) · [Full-table lower bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.table_floor)

## How accurately must we know the device?

Allow the stationary alternative to use a different Hamiltonian

$$
 H\otimes I+I\otimes E+T .
$$

Here $E$ is an arbitrary finite hidden system's energy and $T$ may even couple it to the device. Suppose the operator norm of $T$ is at most $\delta$. Use the specified detector on the device, keep every trial and call the true pass probability $p$. Then

$$
 |p-\tfrac12|\le \frac{29645}{4794}\,\delta .
$$

For example, an error of 0.01 in the device's energy units allows at most 56.19%. A [perfect result requires](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.perfect_needs_error) at least $2397/29645\approx0.08086$ error. This is a sufficient tolerance for rejection. The best constant is unknown. A separate error in measuring $p$ would have to be added to the right side. A measured frequency also needs statistical uncertainty.

**Derivation.** Resolve a stationary mixture into energy eigenvectors of the actual Hamiltonian, including their square-root weights. Split each vector into slices $f$ in an energy basis of the memory. Give each slice the total energy of its vector minus its memory energy, denoted by $a$. The sum of $\|(H-a)f\|^2$ is at most $\delta^2$ by the eigenvalue equations. On the other hand the combined commutator matrices above have [absolute row and column sums](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.cost_bound) bounded by 177870 before division by 28764. Apply $2uv\le u^2+v^2$ to each term with a free scale, sum over the slices, and minimize in that scale. This gives a [lower bound on the same sum](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.required_error) of $(4794|p-1/2|/29645)^2$. [Lean checks the comparison](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.imperfect_law) starting from any such eigenvector ensemble, including mixtures in degenerate levels. The usual finite-dimensional spectral decomposition supplies that representation.

## Setting a wait and reading a clock

Suppose Lina and Max can vary one more thing. A little later the same answers could change. Can they use this to exclude *all* stationary sources, even ones with hidden parts? It depends on who controls the delay.

### Set the wait without telling the detector

Prepare the device, set the two switches and wait for either zero or half a cycle. Use the same detector both times. Our device passes with probability **one at the start and zero after half a cycle**. Every trial counts. This is genuine Schrödinger evolution for the original nine-qubit Hamiltonian.

To check that statement, use the two label coordinates $a,b$ of the encoded device with the signs removed. Before applying the switches its amplitudes at time $t$ are

$$
 f_t(a,b)=\tfrac14(1+(-1)^a z)(1+(-1)^b z),\qquad z=e^{-it}.
$$

Writing the encoded state as $v_0+zv_1+z^2v_2$ separates energies $0,1,2$ with weights $1/4,1/2,1/4$. The switches commute with the Hamiltonian. The [equation of motion](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.schrodinger) holds in all 512 coordinates. The [pass probability](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.timed_rate) is $(1+\cos t)/2$ for each question pair.

Assume the wait acts freely on **everything the detector can use**, including hidden memory. The choice has no other route to the detector. A stationary input is the same after either wait, so *any* common downstream procedure gives identical statistics. It [misses by at least half](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.imposed_floor) on one of the two tests. If a suspected source can change the tested rate by at most $d$ and two other errors are bounded by $a,b$, its observed difference is [at most](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.delay_margin) $d+a+b$.

That premise is strong. Two [local button presses](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.wait_by_controls) can imitate a half cycle on the ready state. Applying a gate to a subsystem is different from waiting under the total Hamiltonian. A controller that sets a global wait already has access to a schedule. We cannot quietly give an internal observer that ability.

### Read an extra clock and keep every trial

Now give both accounts a clock with three levels. Keep the same device, its Hamiltonian and both fresh interventions. Pair $v_n$ with clock state $|n\rangle$ of energy $2-n$. The single source

$$
 |\Psi\rangle=\sum_{n=0}^{2}|n\rangle\otimes v_n
$$

has total energy two. It is normalized, stationary and prepared before the observers choose. The very same [two switches](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.common_history) act only on the device. The clock reader may independently choose a phase setting $t$. It reports one of four outcomes $k=0,1,2,3$, using rows $r_{kn}=e^{-in(t+k\pi/2)}/2$. Their [four effects](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.complete_time) sum to the identity. The clock result is random, with each value equally likely.

For **every** device test $F$, both switch choices and every phase setting, the [full joint prediction](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.same_experiment) is

$$
 \Pr(k,\text{yes}\mid i,j,t)=\tfrac14\,\Pr_{\rm evolving}(\text{yes}\mid i,j,t+k\pi/2).
$$

For example at setting zero the four conditional pass rates are 100%, 50%, 0% and 50%. The corresponding probabilities of the reading **and** a pass are 25%, 12.5%, 0% and 12.5%. Together they give [50%](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.marginal_hit). The device alone remains stationary. Sorting by a clock gives exactly the changing predictions without discarding failed trials. There is no way here to *choose* which quarter will occur.

The extra clock costs a physical system. Its [readout mixes energies](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.moving_event). This construction applies when the same kind of readout is available in both accounts. It does not allow a closed energy-conserving reader with a stationary meter to supply the measurement for free.

### How small can that extra system be?

If a single clock-only result of nonzero probability must recover the **entire ready state**, three levels [suffice](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.clock_witness) and [are necessary](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.clock_minimum). Allow an arbitrary mixed stationary source and include all companions in the clock. Assume the total energy is the sum of device and companion energies. The recovered state has nonzero cross terms from energy zero to energies one and two. Stationarity forces both gaps to exist on the companion side. Two levels can only supply one positive gap.

There is a [four-test version](../../explainer/index.html#proof/ClockNetwork.Intervene.Relay.small_clock_error). Use zero for both switches and the first clock outcome at phase zero. Test the device with the four effects $|v_0\pm v_n\rangle\langle v_0\pm v_n|$ for $n=1,2$, using the original unnormalized components. Each vector has squared norm at most one. For each sign count the fraction of **all** trials giving both this clock reading and a yes. The plus-minus differences are $1/8$ and $1/16$. A clock of dimension at most two must give zero for one difference. It misses at least one of the four joint rates by **$1/32$**, even if its own clock-reading probability differs. These extra calibrated tests see energy coherence. The original answer check alone does not give this dimension bound.

The underlying construction goes back to [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885). [Favalli and Smerzi](https://arxiv.org/abs/2003.09042) analyze finite clock observables and recovery of Schrödinger evolution. The contribution here is the comparison on this particular device, with the same independent controls, full joint probabilities and a finite four-test cost for this stationary explanation.

## Why this leaves the larger question open

The clock, witness and route all occur in the physical law. The score itself does not ask for a particular clock reading. It can reveal that the supplied state fails a stationarity requirement. To blame the act of reading, we must also explain the preparation and compare what happens with the reader disengaged. [A second test](CONTACT.md) shows why a fixed interaction and the free energy of a pair of clocks can give different answers.

## What might be new?

The question-and-answer experiment builds on [van der Lugt, Barrett and Chiribella](https://arxiv.org/abs/2208.00719) and the clock variation in this project. Their causal test and this fixed-device test have different assumptions. The restriction on the meter is an instance of the symmetry and measurement principles discussed by [Marvian and Spekkens](https://arxiv.org/abs/1212.3378) and [Navascués and Popescu](https://arxiv.org/abs/1211.2101). Equal device states predicting equal outcomes is standard quantum mechanics.

The candidates here are the **exact answer test for the original guarded Hamiltonian**, the matching example for the entire table, the sharp one-reading bound, and how one shared excitation changes that bound. These are mathematical results for this model. The model was built for the research program. These are neither experimental observations nor a resolution of a general conjecture about time.

## Reproduce the calculation

The [independent matrix check](../../explainer/index.html#check/time/check_clock_intervene) starts from the bit rules. It recovers the integer certificate by solving a singular linear system and verifies both equations with integers. Separately it diagonalizes the full Hamiltonian, tests every matrix element within each of its 33 energy levels, applies the actual control gates to every retained branch and compares 64 joint clock states with ordinary evolution. The numerical tolerances are checks on the interpretation. The Lean proof uses exact arithmetic.

## Proof files

* [Exact small matrices](../../explainer/index.html#source/studies/formal/ClockInterveneCertificate.lean)
* [From four to nine coordinates](../../explainer/index.html#source/studies/formal/ClockInterveneLift.lean)
* [Restore the physical signs](../../explainer/index.html#source/studies/formal/ClockInterveneObservable.lean)
* [Zero expectation in every stationary state](../../explainer/index.html#source/studies/formal/ClockInterveneStationary.lean)
* [The full table and the gap](../../explainer/index.html#source/studies/formal/ClockInterveneQuestion.lean)
* [Independent operations on the original device](../../explainer/index.html#source/studies/formal/ClockInterveneControls.lean)
* [Two encoded questions](../../explainer/index.html#source/studies/formal/ClockInterveneCode.lean)
* [Unconditional output law](../../explainer/index.html#source/studies/formal/ClockInterveneTable.lean)
* [A stationary input attaining the bound](../../explainer/index.html#source/studies/formal/ClockInterveneAttain.lean)
* [Physical probabilities and exact optimum](../../explainer/index.html#source/studies/formal/ClockInterveneResponse.lean)
* [Energy changes caused by a clock read](../../explainer/index.html#source/studies/formal/ClockInterveneSpin.lean)
* [Which part of the detector is visible at energy one?](../../explainer/index.html#source/studies/formal/ClockInterveneFirstEnergy.lean)
* [Bound for any mixture of energies zero and one](../../explainer/index.html#source/studies/formal/ClockInterveneOneBound.lean)
* [The initial clock intervention](../../explainer/index.html#source/studies/formal/ClockInterveneReading.lean)
* [Reversible coupling between two device coordinates](../../explainer/index.html#source/studies/formal/ClockInterveneCoupler.lean)
* [Exact transfer operators](../../explainer/index.html#source/studies/formal/ClockInterveneRotate.lean)
* [Send the result through the apparatus](../../explainer/index.html#source/studies/formal/ClockInterveneRoute.lean)
* [Exact optimal success after one read](../../explainer/index.html#source/studies/formal/ClockInterveneOneRead.lean)
* [Physical support of each coupler](../../explainer/index.html#source/studies/formal/ClockInterveneLocal.lean)
* [Transfer the measured clock bit](../../explainer/index.html#source/studies/formal/ClockInterveneSwap.lean)
* [A stationary excited input wins after one read](../../explainer/index.html#source/studies/formal/ClockInterveneCounterexample.lean)
* [Two readings from the ground state](../../explainer/index.html#source/studies/formal/ClockInterveneTwice.lean)
* [Replace the read by a reversible rotation](../../explainer/index.html#source/studies/formal/ClockInterveneCoherent.lean)
* [A record-free control for the excited input](../../explainer/index.html#source/studies/formal/ClockInterveneErase.lean)
* [What a stationary meter cannot read](../../explainer/index.html#source/studies/formal/ClockInterveneMeter.lean)
* [What an entangled notebook can show](../../explainer/index.html#source/studies/formal/ClockInterveneArchive.lean)
* [Three occupied energies](../../explainer/index.html#source/studies/formal/ClockInterveneBands.lean)
* [The evolving preparation](../../explainer/index.html#source/studies/formal/ClockInterveneDynamics.lean)
* [One stationary state with a clock](../../explainer/index.html#source/studies/formal/ClockInterveneHistory.lean)
* [Four outcomes of a clock reading](../../explainer/index.html#source/studies/formal/ClockInterveneFourTimes.lean)
* [Every joint detector probability](../../explainer/index.html#source/studies/formal/ClockInterveneJoint.lean)
* [Why the extra clock needs three levels](../../explainer/index.html#source/studies/formal/ClockInterveneClockSize.lean)
* [Four tests of clock dimension](../../explainer/index.html#source/studies/formal/ClockInterveneProbe.lean)
* [A freely chosen wait](../../explainer/index.html#source/studies/formal/ClockInterveneDelay.lean)
* [Bounding the integer matrices](../../explainer/index.html#source/studies/formal/ClockInterveneRow.lean)
* [Stability of the parity identity](../../explainer/index.html#source/studies/formal/ClockInterveneResidual.lean)
* [Error at an assigned energy](../../explainer/index.html#source/studies/formal/ClockInterveneSpread.lean)
* [Unknown interactions and hidden memory](../../explainer/index.html#source/studies/formal/ClockInterveneStability.lean)
