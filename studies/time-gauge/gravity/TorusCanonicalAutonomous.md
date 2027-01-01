# A stationary control constraint for the triggered gravitational clock

Import `TorusCanonicalAutonomous`. The namespace is
`ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous`.

**Main result.** `installed` constructs a normalized vector in the kernel of one
time-independent positive operator. A single POVM on this Hilbert space reads a
control label and two retained clock tapes and ports, or a busy flag. The control
label has three settings with equal probability. Two settings use the same
input, thresholds and second intervention. Turning the first gravitational probe
off raises the joint probability of that setting and a bright second port by
more than 1/24. The third setting uses the dependence witness of
`Successive.one_plan`. Its unconditioned two-port subtable has determinant
greater than 1/4608. No busy or timeout counts are discarded. These are
differences in probabilities, requiring statistics to estimate. A single outcome
does not include mutually exclusive alternatives.

For any positive chart width, nonzero expansion parameter, apparatus, array
clock, probe slot, positive patch radius and unit radiative input, the result
holds at all sufficiently small positive Planck parameters and all matched
frames. It is uniform over the unknown normalized amplitudes of the installed
phase register. `autonomous` gives the same bounds on compact input sets for
arbitrary finite admissible phase menus. It also includes an evolution from
blank memory. The settings, frame and discretization determine the installation.
Neither the readout nor the Hamiltonian receives an interrogation time.

## The instructions and the constraint

The fibres are finite direct sums of copies of the **full** translation-neutral
Hilbert space. For a tape budget k per search, the controller has H = 2k + 2
logical transitions. Each monitoring instruction on an active branch writes an
actual ordered Kraus tape, compares its displayed value with the threshold,
then parks that branch or advances it by the actual nonlinear chart propagator.
On a parked branch later instructions leave its record intact. The first port
uses the retained first stop and the second clock samples begin on the next
tick with that port's unnormalized output. Timeouts suppress the corresponding
interventions. A final forward transfer aligns branches on a common slice.
`advance_ink`, `start`, `again`, `finish` and `finalBank_at` establish equality to
`Trigger.guarded` as vectors. The program contains individual instructions,
without a gate for sampling a precomputed joint probability table.

For each directed instruction W the propagation constraint contributes the
squared residual ‖ξ_dst − W ξ_src‖². Each W is an isometry. `turn` gives an
explicit reversible two-register realization. `fixed_links`, `exact_kernel`
and `cube_kernel` identify the consistent states. `joint_commute` proves that
the compressed effects commute with the constraint. On its closed kernel,
`readout_symmetric`, `readout_pos` and `readout_total` give symmetric positive
bounded effects summing to the identity. `readout_equal` identifies their Born
law with the literal record projectors `direct` on all legal states. Projection
onto the solution space need not preserve products. The alternative linear
history with idle slots has the exact resource tradeoff `idle_cost`.

## Blank launch and autonomous evolution

The main counter has d = 3H bits. At a vertex S, the instructions performed
are the first min(|S|, H). A bit edge implements the next instruction or an
idle operation. Every unoriented edge is represented twice, so the generator
is half the constraint matrix. `cube_action` intertwines its action on legal
prefixes with the ordinary Boolean-cube Laplacian. `cube_schrodinger` and
`cube_evolves` solve the full unitary evolution. At elapsed apparatus time u
a subset S carries scalar amplitude

    exp(−i d u) (i sin u)^|S| (cos u)^(d−|S|)

times the corresponding legal prefix vector. Starting from the empty vertex
there are no intervening externally applied gates. The input at that vertex is
the common gravitational launch at −a/4 with empty tapes and a separate
phase register. A fixed edge transports to the selected entry.

The stationary solution is the equal-amplitude history. In that solution or
anywhere in the running band π/4 ≤ u ≤ 3π/4, the probability of an unfinished
record is at most (27/32)^H. The result follows from the generating function of
the counter's Hamming weight. Conditional on completion the exact record law
is the weighted sum of the original stopped-tape laws, with weights equal to
the squared phase amplitudes. `Shows.erasure` states the unconditioned equality.
`raster_complete` gives exact completion at π/2. `raster_return` proves return
to blank at π, so this device is reversible and the read window matters.
The initial state for the run has positive mean energy and is distinct from
the stationary kernel state.

## Signals, timing and resources

* `guaranteed` bounds the full record error including the busy outcome, the
  two-port marginals and the chance of timeouts or a failed separation check.
  The controller estimates the log-scale separation from the second stopping
  index j as tick × (1+j), within 4 × spacing on a good report.
  `coherent` gives convergence in Hilbert norm on the entire signal and
  record register. The comparison vector keeps complex tape amplitudes and
  both successive unrestricted radiative updates at the actual selected
  endpoints. It has zero unfinished part. There is no guarantee on the
  normalized state given an arbitrarily rare record.
* `measured_shift` and `measured_minor` give respectively 1/8 and 1/512
  margins before including the three-setting probability. `jointWeight_eq`
  and `jointProb_eq` account for the exact factors in the single-state test.
* `boot_energy` and `rack_bound` give launch mean d and operator norm at
  most 2d for the generator in these units. `necessary` proves for any
  bounded Hamiltonian G/2 on the same counter that couples only identical
  or adjacent levels and starts blank,

      H × Pr(complete at u) ≤ |u| ‖G − e I‖ / 2

  for every real e. The event is completion at that instant. The proof
  conjugates G by the two counter phases ±π/2 to bound the derivative of the
  mean count. `raster_serial` and `raster_cost` verify the linear order of
  the cost here. This bound requires the serial architecture.
* For k ≥ 2, tick = 2a/(5k). `preset_line` gives one timetable and
  `preset_cover` covers the entry bracket [−a/4,−a/8] to less than one tick.
  The hardware represents its actual discrete phase values exactly. No
  equality with evolution at a rounded real offset is assumed.
* `phase_information` separates ⌊k/70⌋+1 entries using just the first printed
  stopping index. A common alternative finite measurement that encodes the
  phase only in unit program states and simulates those first-index probabilities
  within η on all events must have dimension at least
  (⌊k/70⌋+1)(1−ε−η) for sufficiently small h, for any fixed ε > 0.
  `capacity` allows arbitrary nonorthogonal pure programs. Any fixed extra
  apparatus can be included by pulling its measurement back to the program.
  This lower bound concerns reproducing the logs, not just the limiting two
  ports, whose marginal law loses the entry information.

**Scope.** The construction adds a calibrated reversible counter, a finite
phase program and coherent records to the reduced chart. Its propagation
constraint is an additional control law. The supplied chart gauge, clock
calibration, tape length, thresholds, and endpoint-dependent propagators
remain inputs. The running parameter u is the auxiliary apparatus time.
No identification with gravitational proper time is used. The autonomous
controller removes an external sequence of tick and probe commands. It
does not derive the hardware from the vacuum Einstein equations or remove
the need to prepare a phase register. Finite program size need not mean
small Hilbert dimension or spatially local implementation. The construction
does not assert gauge independence, irreversible recording, or a rate in h.
