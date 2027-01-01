# Could a resident tell that a transition happened?

[Study 26](README.md) · [Stationary laboratories](StaticChoice.md) · [Records in one law](Records.md) · [Paths and jumps](StaticSources.md)

**A resident can rule out a specified source of static correlations. What counts as a test depends on which parts of the experiment the resident can hold fixed.** A channel describes how outputs depend on inputs. Establishing that dependence still leaves open whether a particular change took place.

Suppose all the resident can read is a finite notebook $z$, including the settings, reported outcomes and clock readings. Any distribution $p(z)$ fits the state $\sum_z p(z)|z\rangle\langle z|$ with a Hamiltonian diagonal in that basis. This elementary construction allows the Hamiltonian and encoding to be chosen for the fit. It gives no reason to expect a fit to a prescribed law, additional incompatible measurements or independently chosen interventions.

## Three settings that can exclude a shared state

Start with a maximally mixed qubit. Measure one of the Pauli observables $X,Y,Z$ projectively and repeat the same measurement with the identity channel between the two contacts. Each outcome is individually fair. Each pair agrees with certainty. Ried and colleagues compare this pattern with measurements on two separate qubits. Their experiment assumes the order of the contacts. Even their passive protocol specifies how the first outcome determines the outgoing state. [Ried et al., pp. 2–3](https://arxiv.org/pdf/1406.5036v1#page=2), [Table I](https://arxiv.org/pdf/1406.5036v1#page=6)

Here is the bound for one fixed two-qubit state, the same calibrated observables at both sites and all trials counted. Write $F$ for the swap of the qubits. Then

$$
S=X\otimes X+Y\otimes Y+Z\otimes Z=2F-I.
$$

The largest eigenvalue of $S$ is 1. The three sequential correlations sum to 3. Even the identity channel passes this test, so the excess cannot certify that the qubit changed **between** contacts.

**With noise.** Replace the identity by $\rho\mapsto v\rho+(1-v)I/2$, with $0\le v\le1$. The sum becomes $3v$. For $v\le1/3$, $(I+vS)/4$ is a shared state giving the entire Pauli table, including the vanishing cross-axis correlations and unbiased marginals. Its eigenvalues are $(1+v)/4$ three times and $(1-3v)/4$ once. This is the maximally mixed input case of a test that reconstructs an operator from the correlations and checks positivity. [Fitzsimons, Jones and Vedral, Eqs. (4)–(6)](https://arxiv.org/pdf/1302.2731v1#page=2), [Tolotti, Blank-Matthews and Parzygnat, preprint, Proposition II.3](https://arxiv.org/pdf/2610.10004v1#page=6) and [Proposition III.5 with $\lambda=1-v$](https://arxiv.org/pdf/2610.10004v1#page=9)

**Without a common calibration.** Let $P,Q$ be the projectors for the two reported outcomes and $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$. With the identity channel,

$$
p(P,Q)=\tfrac12\operatorname{tr}(PQ)
=\langle\Phi^+|P^{\mathsf T}\otimes Q|\Phi^+\rangle .
$$

A static Bell pair reproduces every probability if the first reader can reverse its $Y$ label while keeping $X,Z$ fixed. The transpose changes the assignment of measurements. More generally, a channel's Choi matrix divided by the input dimension is a state. Replacing the channel by that state also requires the corresponding measurement effects to sum to identity. An instrument only fixes the partial trace of the sum of its Choi matrices, so that replacement can fail. [Costa et al., pp. 2–4, Eqs. (2)–(7)](https://arxiv.org/pdf/1710.01776v2#page=2)

Relative alignment can itself be tested in a richer setup. In parallel Bell tests, Bowles and colleagues use additional joint measurements to align the $Y$ signs across qubits, leaving a common transposition freedom. That calibration uses more systems and settings than the three comparisons above. [Bowles et al., §I C, Lemma 3](https://arxiv.org/pdf/1801.10446v4#page=6)

## What could an independent setting establish?

Ried and colleagues independently prepare the outgoing qubit in their intervention protocol. This lets them reconstruct the map relating the exposed ports. The passive data generally fail to determine that map. [Fig. 2 and data analysis, pp. 3–4](https://arxiv.org/pdf/1406.5036v1#page=3)

For a fixed shared source, any complete local operation leaves the unconditioned state at a disjoint, untouched reader unchanged. Suppose instead the resident keeps only trials with a local success flag. **Equal success rates for both settings still allow a false signal.** Here is the two-setting case of the connection between remote state preparation and state discrimination. [Bae, Hwang and Han, Eqs. (4)–(7)](https://arxiv.org/pdf/1102.0361v3#page=2), [Eqs. (11)–(14)](https://arxiv.org/pdf/1102.0361v3#page=3)

Let $\sigma$ be the common remote state before sorting, $\rho_0,\rho_1$ the normalized states in the kept trials and $\eta>0$ the common fraction kept. The discarded parts $\sigma-\eta\rho_x$ must both be positive and have trace $1-\eta$. Taking the trace norm of their difference gives

$$
\eta D\le1-\eta,\qquad D=\tfrac12\|\rho_0-\rho_1\|_1.
$$

The upper bound $\eta=1/(1+D)$ is attainable if the source can be chosen and the local reader can measure a purification of

$$
\sigma=\frac{\rho_0+\rho_1+|\rho_0-\rho_1|}{2(1+D)} .
$$

Indeed $|A|\ge\pm A$ for Hermitian $A$, so both discarded parts are positive. On the purifying system use the success effect $(\sigma^{-1/2}\eta\rho_x\sigma^{-1/2})^{\mathsf T}$ in the Schmidt basis, with inverses on the support. Its complement gives failure. This construction assumes access to those effects, which a [conserving apparatus](StationaryMeter.md) may lack.

For a classical example, give both sites the same fair bit. The local site keeps every match with its independently chosen setting and half the mismatches. Either setting keeps three quarters of trials. The distant bit agrees with the setting on **two thirds** of kept trials and half of all trials. The bound is tight with $D=1/3$.

## What if the global order is left open?

* **A causal inequality.** In the guessing game of Oreshkov, Costa and Brukner, a definite causal structure, freely chosen fair bits and closed laboratories imply success at most $3/4$. A process matrix can exceed this bound. Each laboratory still has a specified input, an operation and an output. The bound tests the joint assumptions about these events. [Eqs. (1)–(2) and Figs. 1–2](https://arxiv.org/pdf/1105.4464v3#page=2)
* **A selection control.** Silva and colleagues reproduce process-matrix correlations with a class of preselected and postselected states. The preparation and final selection have a definite temporal order. Their simulation discards failures, so the conditional data alone cannot establish that the process is available on demand. [Silva et al., §§VIII–IX](https://arxiv.org/pdf/1701.08638v2#page=8)
* **Two stored readings.** Giovannetti, Lloyd and Maccone obtain the usual sequential probabilities by reading two memories at one clock value in a stationary history. Their interaction contains two pulses at specified readings $t_1<t_2$. The memories start ready and retain the answers. The arrangement supplies the order that the joint readout recovers. [Eqs. (32)–(39)](https://arxiv.org/pdf/1504.04215v3#page=5)
* **Changing clocks.** In a two-clock example, Baumann and Lock compare different solutions of one constraint. A change local to one subsystem relative to one clock can involve several subsystems relative to the other, even though the probabilities agree. Encoding a timed coupling in the constraint preserves the target subsystem in their example, with the timing spread out relative to the second clock. They use ideal clocks. [Baumann and Lock, preprint, p. 3 n. 1](https://arxiv.org/pdf/2603.08845v1#page=3), [§§V–VI, Eqs. (47)–(55)](https://arxiv.org/pdf/2603.08845v1#page=11)

For a resident, the strongest comparison here would vary a setting independently of the source, keep the distant reader fixed and count every trial. A change in the distant distribution would exclude a shared source with disjoint local operations and no communication. A stationary history containing the contacts and both records is a different hypothesis. To distinguish that history from an actual transition, one still needs an observable on which the two accounts disagree.
