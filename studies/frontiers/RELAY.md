# Can two observers rule out a stationary clock?

**Yes for the nine-qubit device with its original law.** A simple check on the answers succeeds on every trial in the target model. Every stationary state of the same device passes exactly half the time. This includes excited states, mixtures and hidden preparations chosen separately for each pair of questions. The device is allowed to pass a message.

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

## Why this leaves the larger question open

The clock, witness and route all occur in the physical law. The score itself does not ask for a particular clock reading. It can reveal that the supplied state fails a stationarity requirement. To blame the act of reading, we must also explain the preparation and compare what happens with the reader disengaged. [A second test](CONTACT.md) shows why a fixed interaction and the free energy of a pair of clocks can give different answers.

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
