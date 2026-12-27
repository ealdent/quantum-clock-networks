# How small a hidden system explains the entire experiment?

**For the repeated Bell experiment we can give an exact answer.** Give each observer $m$ possible settings. After sufficiently many repeats, a globally stationary explanation needs an uncontrolled quantum system of dimension at least $m$. A system of dimension **exactly $m$** suffices. It reproduces the probability of every possible answer sheet, with the original local comparisons. It can do so however many copies the experimenters add.

The result charges everything retained **outside** the two controls. It allows an additional accessible memory of arbitrary finite size and spectrum that really does receive its prescribed phase turn. The construction chooses this spectrum to fit the grid of settings. It also needs joint access to the accessible memory and hidden system at the meter source. If the link spectra or delivery device are fixed independently, the upper construction need not be available.

## Example with eight settings

Say the clock pairs together occupy the higher state a total of 19 times. In units of one excited pair their energy is 19. The stationary source assigns the outside register energy $-3$ and the accessible memory energy $-16$. The three contributions sum to zero. They remain in coherent superposition with all the other possible totals. No one measures the number 19.

* Turning the accessible link in any of the eight ways gives its occupied level a whole number of phase cycles. It has no observable effect.
* The hidden register stores the remainder on division by eight. Its possible energies are $0,-1,\ldots,-7$, even for a much bigger batch. An additive constant can shift the energy zero.
* The meter source uses both registers to issue the meters. It never needs the observer's choice or the clocks again.

The [decision test](DECISION.md) with eight settings and 176 repeats has a calculated pass probability above $63/64$. The [outside bound](OUTSIDE.md) therefore excludes all systems of dimension seven or less. This finite numerical example combines a matrix calculation with the general proof. The [Bell theorem in Lean](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Bridge.bell_dimension) establishes the result for every $m\ge2$ and all sufficiently large repeat counts.

## Why the imitation is exact

Let $h$ denote a clock energy. Choose a representative $R$ giving the same phase as $h$ in one step of the setting grid. Put $R-h$ on the accessible arm and $-R$ outside. The register labels are coherent, so an entry $\rho_{ij}$ of a mixed clock state becomes the same entry between the corresponding labelled basis states. Every occupied branch has total energy zero. Equal energies get the same label, including all degeneracies. This is a [stationary extension](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Bridge.Encoding.stationary) prepared before either choice.

The meter source receives the two parts of this label. If its desired state has entries $\tau_{bc}=\sum_d w_{bd}\overline{w_{cd}}$, send the label for energy $h$ to
$$
   \sum_{b,d} w_{bd}\,|b\rangle_{\rm meter}\,|-h-F_b,d\rangle_{\rm environment}.
$$
Here $F_b$ is the meter energy. The emitted energy plus the remaining energy is exactly $-h$. Different used labels have different total energies. Extra environment labels make this an isometry on the unused inputs too. Tracing out the environment keeps precisely the entries with $h_i+F_b=h_j+F_c$. The joint output is the [total-energy average of the proposed output](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Bridge.stationary_copy). All conserving measurements give identical statistics, even on a coherent batch of copies.

For one Bell pair $h$ is zero or two. The incremental turn on the total energy of one excited pair is $2\pi/m$. Thus all batch energies together need at most $m$ phase representatives. More generally, the same construction works when occupied phases are $m$-th roots of unity. The bound on the number of representatives is independent of the number of copies.

## Why a smaller hidden system fails

For an exact fit, the stationary source must pass the very same scoring rule as the proposed one. The [largest possible score](OUTSIDE.md) with at most $m-1$ outside phases is $1-1/m^2$. The proposed preparation eventually exceeds that. Lean connects the likelihood calculation to the full product measurement on the actual clocks and meters, and pulls any fixed later detector back through an arbitrary isometric delivery. Thus the [dimension criterion](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Bridge.grid_cost) applies to every admissible channel in this model. Each setting is drawn once per batch. A batch with $n$ repeats uses $4n$ pairs per source.

## What this settles

Increasing the number of repeats alone cannot force the outside system to grow without limit at a fixed grid. Increasing the number of independent **options** can. The result gives a falsifiable resource requirement for a stationary account. It also demonstrates exactly why an inference from successful intervention to the creation of time would go too far.

[Use one larger clock per observer](PATTERN.md) · [Reproduce the emission matrices](../../explainer/index.html#check/time/check_clock_phase_cost) · [Return to the key findings](REVIEW.md)

## Lean proofs
* [Stationary extension with a coherent energy label](../../explainer/index.html#source/studies/formal/ClockInterveneAddress.lean)
* [Meter source and full isometry](../../explainer/index.html#source/studies/formal/ClockInterveneReleaseMeters.lean)
* [Store whole turns on a controlled arm](../../explainer/index.html#source/studies/formal/ClockInterveneRemainder.lean)
* [One device for every setting](../../explainer/index.html#source/studies/formal/ClockInterveneSimulate.lean)
* [Product Born probabilities](../../explainer/index.html#source/studies/formal/ClockInterveneParallel.lean)
* [Reordering the degrees of freedom](../../explainer/index.html#source/studies/formal/ClockInterveneTransport.lean)
* [One private number per observer](../../explainer/index.html#source/studies/formal/ClockInterveneParallelInput.lean)
* [Every answer sheet as a physical measurement](../../explainer/index.html#source/studies/formal/ClockInterveneLocalSchedule.lean)
* [Moving a detector through a delivery](../../explainer/index.html#source/studies/formal/ClockIntervenePullEffect.lean)
* [A single register across a whole batch](../../explainer/index.html#source/studies/formal/ClockIntervenePeriodic.lean)
* [The precise class of stationary explanations](../../explainer/index.html#source/studies/formal/ClockInterveneApparatus.lean)
* [Sufficiency and necessity with calibrated meters](../../explainer/index.html#source/studies/formal/ClockInterveneExactSize.lean)
* [All large enough repeat counts](../../explainer/index.html#source/studies/formal/ClockIntervenePhaseCost.lean)
* [Every grid size with Bell pairs](../../explainer/index.html#source/studies/formal/ClockInterveneBellCost.lean)
