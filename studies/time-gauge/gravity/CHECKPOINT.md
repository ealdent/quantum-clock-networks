# Quantum gravity from clocks · 1 January 2027

[Research plan](PLAN.md) · Local worktree on `research/quantum-gravity`, based on `4268c9a`. AI-assisted derivations and Lean proofs, pending independent review.

## What passed

[SplitGravity.lean](SplitGravity.lean) proves `ADM.Split.W.brackets`. For a polynomial, volume-weighted version of Lorentzian vacuum ADM on a periodic three-dimensional space, all three divided commutators approach the expected right sides between any fixed pair of polynomial quantum states. The same growing sequence of grids works for all three. The bracket of two normal deformations yields a spatial shift depending on the metric. `W.metric_response` compares it with an independently discretized shift, including any fixed finite list of further linear commutators.

The distinction between changing and freezing the metric is measurable in the [classical symbol test](SplitADMProbe.lean). The respective derivatives at the unit metric are −15 and −1. These numbers refer to classical symbols. They are not values of a quantum probability.

* [Equations, regulator and literature](SplitSources.md) specify the weight −5 smearings, symmetric projection and point splitting.
* [Classical limit](SplitLimit.md) and [ADM identities](SplitADM.md) cover smooth data and keep all derivatives of the field-dependent shift.
* [Wick contraction rules](SplitWick.md) and the [curvature check](SplitADMStencil.lean) give a single contraction for each pair after cancellation. Exactness on the grid refers to the actual lattice Poisson bracket. Continuum closure is a limit.
* [Fourier reconstruction](SplitWickLimit.md), [Hermiticity](SplitForm.lean) and [operator compositions](SplitTree.lean) locate the limit on a common test space. Products are taken **before** removing the cutoff.

## What fails beyond the pair theorem

* [Normals](SplitNormal.md) have no Hilbert-vector column at **any** nonzero finite polynomial input when the lapse is nonzero. The [spatial classification](SplitSpatial.md) gives precisely the constant translations as the shifts that act on these inputs. The domain depends on the inner product and on the prescribed form.
* [A third gravitational constraint](SplitRepeat.md) fails for the same grids. Translate twice with the constant unit shift along the first axis and take the uniform normal. The continuum Poisson result is identically zero. At least one fixed polynomial matrix element of the nested commutator grows at least as fast as a positive multiple of the fifth power of grid width on a subsequence. The measured defect vanishes precisely when the translation stencil is odd.
* [A linear repair](SplitRepair.md) leaves the mean-zero part unchanged and uses a [centered stencil](SplitCenter.md) on the constant part. [Oddness](SplitOdd.md) is precisely the criterion for a translation convolution to have exact Wick brackets against every chart. All three pair limits survive, all purely spatial bracket trees converge, and arbitrary finite lists of translations can act outside safe trees. In particular the previous translation counterexample now has zero limit.
* [Three normals alone](SplitThreeTest.md) also fail. For the lapses \(\cos(x_0),1,\cos(x_0)\), a fixed combination of matrix elements is exactly \(-3N^3(\sin h/h)^2\) after dividing by \(22!\), with \(h=2\pi/N\). Replacing the inner pair by the independently discretized metric-dependent shift gives zero in that test. The full error survives finite compression. Even divergent scalar resets cannot repair this. [Related work](SplitIteratedSources.md) explains why pair limits alone leave this question open.
* [The number probe](SplitEnergy.md) detects a different failure for every nonzero lapse. The first bracket is exact and the next vacuum matrix element diverges. This test uses an extra observable.

## What changes when the input moves with the cutoff

The [sharp lower bound](SplitMoment.md) applies to arbitrary inputs in any common Hilbert completion satisfying the adjoint graph identity. For nonzero lapse, inputs tending in norm to a nonzero vector force divergent normal outputs even after arbitrary scalar subtraction. For width \(N\) the sharp scale is \(s=N^{27/2}/32\). The [return-probability result](SplitMomentPulse.lean) excludes convergence to unitary evolution at fixed time resolution, conditional on cutoff groups with the prescribed generator.

After division by \(s\), [every fixed moment](SplitTotal.md) of the normal converges on polynomial pairs to the centered Gaussian moment with variance proportional to the spatial average of the squared lapse.

## Dynamics and weak limits

* [Finite occupation cutoffs](SplitFinite.md) retain any fixed product exactly on every fixed polynomial input for sufficiently fine grids. They yield [actual unitary groups](SplitCap.md) on a common occupation Hilbert space. No uncompressed self-adjoint extension is needed for this construction.
* [Mixed lapse products](SplitJoint.md) converge after rescaling to the moments of a commutative Gaussian field. The commutator goes to zero in norm on the tested words. The limit loses the metric-dependent gravitational bracket.
* For a unit input and a nonzero lapse, the [return probability](SplitGaussianPulse.md) at time \(t/s_j\) tends to \(\exp(-V(f)t^2)\). On intervals whose lengths times \(s_j\) diverge, the [average transition probability](SplitGaussianWindow.md) to any fixed test goes to zero even for moving unit inputs. Exceptional times are possible.
* [Approximate eigenstates](SplitEscape.md) with bounded norm and residual \(o(s_j)\) have vanishing overlap with every fixed vector. The center may drift arbitrarily. Width-scaled resolvents in the same regime tend strongly to zero on fixed inputs.

## What the clock can read

[One additive clock constraint](SplitHistory.md) has an explicit positive solution space at every finite cutoff, for any one chosen lapse. Each active clock reading returns the corresponding gravitational orbit. For nonzero lapse no [normalizable clock](SplitClock.md) obeying this scaled equation retains positive marginal probability on a fixed target. Even a whole bounded window in rescaled time loses its weight.

A [paired measurement](SplitHistoryComparison.lean) keeps all outcomes. With the common label retained, the success probability for telling the two branches apart at relative offset \(t/s_j\) tends to \(1-\exp(-V(f)t^2)/2\). With the label erased the branches have [identical gravity statistics](SplitHistoryErase.lean). The detector is calibrated to the state and the retained label.

## Composing readings

At scale `1/s_j`, [every fixed finite sequence of normal evolutions](SplitPath.md) acts on each fixed vector like a single evolution with lapse equal to the sum of duration times lapse. Two paths agree asymptotically on a nonzero vector, even up to a freely chosen phase, exactly when these sums agree. This includes strong return around closed paths. The approximating single evolution still depends on the cutoff.

There is a [minimal Hilbert space for the limiting overlaps](SplitGNS.md), including superpositions of paths. Its translations are continuous and distinguish different lapse sums. They commute, so the metric-dependent bracket has disappeared at this scale.

## Which changes of spatial coordinates survive?

[The spatial covariance test](SplitCovariance.md) rules out even a projective unitary for a non-volume-preserving pullback on the fixed Gaussian space. Weighting the variance by the eleventh power of a positive volume density restores covariance between geometries exactly when the volume follows the change of coordinates. This construction also works on [actual positive metrics](SplitVolumeMetric.lean) for the sine stretch.

In any larger representation, a unitary implementing a change of coordinates that moves an exact volume sector takes that sector to an orthogonal one. The resulting discontinuity at arbitrarily small stretches motivates using states distributed over a continuous range of geometries.

[A continuous solution](SplitBoost.md) implements the spatial flow generated by the flat bracket of 1 and cosine, and transports all Gaussian lapse readings over the orbit of a positive metric. [The pulse test](SplitOrbitLoop.md) proves that two normal pulses matching the Gaussian clocks with errors smaller than second order on three tested inputs cannot generate that flow on a nonzero state.

## Can the full algebra approach classical gravity?

[One common semiclassical limit](SplitSemi.md) works for all smooth data, all fixed products of nested brackets and every fixed polynomial input in Hilbert norm. A test of the varying metric gives a difference of −14 times the state. The positive threshold for ℏ is existential and goes to zero. [One necessary test](SplitSemiCritical.md) requires ℏ times the site count to vanish.

## Does the obstruction survive on a positive metric?

[On flat vacuum data](SplitFlat.md) the uniform normal applied to the oscillator vacuum goes to zero in norm exactly when ℏ N^(7/2) goes to zero. N counts sites per side. At fixed nonzero ℏ the norm diverges even after any scalar subtraction. Both bounds use equal metric and momentum widths.

[Arbitrary uniform squeezing](SplitSqueeze.md) improves this to ℏ N^(5/2) → 0 for the best choice of widths. A nonzero strong limit after scalar subtraction can only be the scalar subtraction itself acting on the vacuum. The instantaneous generator divided by ℏ has norm at least b N^(5/2) on this vacuum for all uniform squeezes.

## Which gravitational waves does the grid admit?

[The axial-wave test](SplitLaplace.md) finds two curvature prescriptions with identical continuum pair brackets. In the original prescription, some arbitrarily high axial frequencies have bounded quadratic energy. A nearest-neighbor pure second difference restores a lower bound proportional to the square of the frequency over the whole principal band. The result covers one transverse traceless sector of the classical constraint.

[The nonlinear tangent test](SplitTaubWave.md) excludes an isolated axial tensor wave about flat data, even along a differentiable curve satisfying the averaged constraint to little-o of second order. Adding homogeneous momentum can balance that charge only if it has nonzero trace. Under the revised curvature rule, bounded trace forces the metric amplitude to vanish at escaping principal-band frequencies.

[Conformal backgrounds](SplitConfQuantum.md) extend the original vacuum lower bound to any strictly positive smooth metric factor, arbitrary raw momentum and every nonzero smooth signed lapse. With common width d the detected component must satisfy d² N^(7/2) → 0 for strong convergence after scalar subtraction. This is a necessary condition on the displaced column.

## Does the finite pulse have a limit?

[Almost-everywhere failure of convergence](SplitSqueezeClock.md) holds for every preselected refining sequence of uniform widths and scalar shifts in the original prescription. At almost every fixed pulse duration even the ray of the evolved flat vacuum fails to converge. The optimal interval on which the return probability stays uniformly near one is little-o of N^(-9/2) at fixed positive ℏ. This is a kinematical statement for one constraint flow.

## Can a wave satisfy all local constraints?

[An exact axial family](SplitAxialShell.md) solves every smooth vacuum lapse and shift constraint on the torus and, with nodal shifts, every grid equation for both curvature rules. Every finite axial profile in the family lifts to smooth solutions. Using independent smooth shift derivatives at the nodes would instead force every symmetric momentum to vanish on every invertible grid. Both shift prescriptions passed the fixed-test bracket limit.

## Do these data stay on the constraint surface?

[The area rate measures a failed spatial bracket](SplitLongClock.md). On the exact family the mean transverse area changes at rate −tp. For the directed shift rule, a nonzero rate forces two spatial constraints to have a nonzero bracket on every odd grid of side at least three. The same relation holds for a displaced vacuum commutator even though all single constraint expectations vanish. The defect shrinks for fixed smooth shifts and grows on a sequence of shorter waves.

[The transverse test](SplitCrossClock.md) defeats symmetric averaging. On one exact solution, all spatial brackets vanish precisely when a normalized signed kernel along the first coordinate gives the unshifted generator on every configuration. At zero displacement all spatial brackets vanish on this family.

[Mixed brackets](SplitMixed.md) close the remaining case. The spatial or mixed bracket necessarily fails at one exact solution for every such kernel. With bounded momenta and positive lapses, the unshifted divided quantum signal can stay away from zero as the grid is refined. The smooth inputs in that test depend on the grid.

[One fixed lapse](SplitWaveTest.md) now distinguishes two effects. Changing the sampling origin by half a cell reverses the quantum response for a high harmonic, and every finer grid gives zero on that same input. The weak continuum limit of the momenta independently violates the Hamiltonian constraint by −A² at unit lapse. Control of mean square neighbor increments suffices for decay of the mixed quantum response at fixed smooth lapse.

[A geometric clock](SplitAreal.md) now connects the diagonal polarized data to smooth periodic Ricci-flat spacetimes for every positive orbit area. The initial metric and its derivative recover the original ADM data. Area has timelike gradient and its initial rate agrees with every grid. A second marked length starts uniform and varies in space at every sufficiently close distinct reading for nonconstant input.

[The quantum orbit test](GowdyOrbitRead.md) uses the derivative of the marked squared length at unit area. For smooth profiles at any common nonzero amplitude, two preparations give the same physical ray precisely up to a common translation and an additive constant. The homogeneous mode is omitted. The result holds without a mode cutoff. The physical history projector accepts different shapes with probability strictly between zero and one, tending to zero as amplitude increases.

[Reading area](GowdyOrbitClock.md) uses three settings on one occupied harmonic of the projected state. With a known launch time and a local time window, a finite record on one preparation recovers both the normalized orbit area and the unknown harmonic strength. For fixed tolerance the error probability is bounded by a constant divided by the square root of preparation amplitude. The wider-window theorem specifies when additional reference harmonics are needed.

[Canonical reduction](GowdyArealReduction.md) derives the scale pair and the field normalization from the moving ADM slice. Any positive area carries complete data in the chosen chart, before quotient by translations. The metric satisfies the Hamiltonian variation including the response of the global momentum. At uniform data some linearized directions do not arise from any smooth family of exact solutions.

[Quantum mean and scale](GowdyArealHilbert.md) includes the global scale and spatial mean in the averaged Hilbert space. Both time orientations implement the classical wave transfer, and the spatial mean undergoes an exact quantum shear. A scale-dependent phase changes the conjugate translation while keeping every fixed-scale observable unchanged.

[Finite mean readout](GowdyArealReadout.md) recovers log area on a compact time range with a finite set of outcomes, including correlated superpositions of scales. Its accuracy costs a growing shift in momentum. The law is insensitive to the endpoint phase, even though the preparation changes scale translations.

[Global energy clock](GowdyArealCovariant.md) replaces the compact range by an exact translation law. For any target accuracy and failure probability, a finite energy band suffices for all positive orbit areas with a continuous output. This uses a reference area and an orientation.

[Energy bounds](GowdyArealPrice.md) fix the inverse-error scaling of the required clock energy at fixed failure probability. Some clock effects have a nonzero projection defect even on the full two-sign space.

[Two interacting polarizations](GowdyCross.md) gives the exact vacuum and canonical equations, a curvature obstruction to constant diagonalization, and a unique periodic completion from wave histories with one total translation constraint.

[Global vacuum evolution](GowdyCrossCauchy.md) constructs both waves and the remaining metric function at every positive area from a single canonical slice. Two nonzero translation charges can cancel in a genuinely curved solution.

[The mean clock can reverse](GowdyCrossClock.md) even at arbitrary fixed values of two conserved gravitational charges. A curved vacuum family repeats an interval of readings with opposite velocities. The exact reduced Hamiltonian identifies the interaction that spoils the free clock.

[A reversible change of clock](GowdyArealSwitch.md) recovers exactly the admissible polarized histories in both directions. Swapping the area and energy readings preserves their entire absolute-error distribution and the inverse-resolution cost.

[Volume time with both polarizations](GowdyCrossVolume.md) selects a unique slice at every geometric log volume. The ADM action gives an exact $3/4$ speed floor, the two inverse branches and the four field equations in volume time.

[Quantum probability flow](GowdyVolumeFlow.md) derives a signed-scale evolution for bounded, possibly noncommuting wave operators. All log-volume distributions advance by at least $3/4$ of the change in log area in the sense of cumulative probabilities.

[The crossing measurement](GowdyVolumeCrossing.md) changes between the two physical history spaces. The probability of crossing volume $c$ by area $b$ equals the probability of being above $c$ at $b$, in log variables. Each separate orientation has a projection defect of at least $1/\pi^2$ on a suitable state at every threshold.

[The local current](GowdyVolumeCurrent.md) gives the crossing density as the sum of drift and wave contributions on a dense linear domain. All states have absolutely continuous crossing laws, including states of one orientation.

[A cyclic two-field regulator](GowdyVolumePhysical.md) preserves the crossing laws under exact cyclic projection. Scale and wave variables become entangled, with a computed initial rate. The positive wave operator grows at least as the square of the spatial resolution for every state in the indicated refinement regime.

[A probability obstruction under refinement](GowdyVolumeEscape.md) forces scale momentum of order at least $N$ to keep two distinct slices localized. If momentum and the initial log volume are tight, all bounded volume thresholds concentrate their crossing laws within order $N^{-2}$ of the initial log area.

[Local volume evolution](GowdyVolumeUnitary.md) represents the signed crossing measurements by multiplication on two-component wavefunctions. For the square-root factor of the unsubtracted rotor every pair occurs. The exact range in general is determined by the kernel of the adjoint factor pointwise.

[Scalar energy subtraction](GowdyVolumeCost.md) preserves the geometric cone precisely up to the spectral bottom. At tight unscaled momentum, localization at two slices forces bounded absolute error in the integrated subtraction from that bottom. At a fixed second slice localization is equivalent to this action bound together with localization under maximal subtraction.

[Critical-scale limit](GowdyVolumeLimit.md) realizes the necessary linear momentum order. An explicit cyclic two-field packet admits a common subsequence converging uniformly in all thresholds over compact intervals of either reference clock. Both limiting laws have densities. The waves cause strictly detectable excess over pure drift on every interval. The carrier diverges and uniqueness is open.

[Finite action tests](GowdyVolumeChoice.md) distinguish all scalar subtractions at a fixed action distance with one finite set of readings, given tight unscaled momentum and a localized reference output. [Lattice acceleration](GowdyVolumeAccel.md) can be negative for a product packet launched at any log area. This failure of classical convexity coexists with the universal forward cone and has a quantitative connection to entanglement.

[Quantum clock kernel](GowdyVolumeKernel.md) retains the complex momentum overlaps on a common subsequence for all finite offsets. Two positivity conditions survive. The kernel gives the normalized volume density, and some off-diagonal overlap must change on every area interval.

[The maximal scalar subtraction](GowdyVolumeCompared.md) changes the critical clock law by a strictly increasing displacement. [Concentration](GowdyVolumeConcentration.md) gives an explicit two-field refinement with a pure limiting phase, global recalibration and an inverse Lipschitz bound for both prescriptions. The carrier and the physical scale diverge.

[Changing coordinates before quantization](GowdyVolumeMoving.md) removes the linear momentum term directly in the ADM one-form. The resulting two-field regulator has globally strictly convex mean log volume under the stated packet hypotheses. A single threshold distinguishes the two regulators with the same input at unit launch area.

[The spatial limit at a fixed field grid](GowdyVolumeSize.md) is unique in each chart for the tent preparation at carrier $N$. Comparing two interacting rings across two changed links gives locally uniform bounds of order $1/N$ for the clock displacement and its derivative.

[General incoming packets](GowdyVolumeStrong.md) converge in norm to a product with an explicitly translated envelope in both spatial limits. The result covers arbitrary fixed scalar $L^2$ envelopes. The inverse calibration governs the area distribution measured at a volume reading.

[Sequential clock tests](GowdyVolumeSequence.md) have a joint limit. All finite sharp log-volume histories on the indicated carrier sector reduce to a single random initial volume plus the calibrated displacement. Disjoint histories have vanishing complex overlap.

[The volume generator](GowdyVolumeLocal.md) is self-adjoint with a complete local domain characterization. The maximal propagation speed of log area per unit log volume is exactly $4/3$ at every nontrivial fixed model.

[The exact velocity law](GowdyVolumeVelocity.md) identifies the displacement as the time integral of a bounded projection times $4/3$. A single area threshold distinguishes any two volume readings in every nonzero solution, with no moment hypothesis.

[Sustained maximal speed](GowdyVolumeRigid.md) is impossible in the moving two-field rotor after any admissible scalar subtraction, even one that creates a kernel at every area. The finite ground energy is strictly concave as a function of squared area.

[Clock discrimination](GowdyVolumeRobust.md) survives independent scalar subtractions on the two quantizations. For fixed field grid and small nonzero log area, the crossing projection distance tends to one. Two possible radiation profiles and positive packets of bounded absolute bandwidth suffice. Under arbitrary field refinement the proved test times can tend to zero.

[Ground subtraction in the spatial limit](GowdyVolumeMaxTrack.md) has an error bound of order $1/N$ for each quantization at fixed field grid. Every finite history of the tent packet has a limit along the entire sequence. When the field grid changes too, a kinetic and gradient inequality gives strict slopes for the moving ground term and the bare energy separately.

[Radiation and volume entangle](GowdyVolumeStories.md) along one full spatial and field refinement, uniformly on compact time windows away from launch and independently of scalar cuts. On a common subsequence the clock histories of a pure superposition become a classical mixture of two distinct calibrated motions.

[Polarized continuum](GowdyVolumeUVSum.md) constructs an exactly composable unitary radiation tower at each nonzero signed scale momentum. Removing the instantaneous vacuum energy leaves a harmonic phase. Subtracting this phase produces a strong limit on the sector with equal occupations at opposite momenta for every harmonic.

[The volume measurement fixes the divergent translation](GowdyVolumeUVFlow.md). Without it every fixed threshold loses its mass in one direction. Convergence of a proper distribution on even one preparation fixes the subtraction up to a finite limit and implies norm convergence on every input.

[Arbitrary phase choices still permit backward probability flow](GowdyVolumeUVReverse.md) in every momentum band and log-area window. A single unprojected step starting in the radiation vacuum can exceed any proposed bound on reverse probability per unit time at a preset threshold.

[The pair observables fix the evolution up to endpoint phases](GowdyVolumeUVUnique.md) under composition and preservation of momentum support. All such implementations admit the reversals.

[A balanced high harmonic](GowdyVolumeUVHigh.md) reverses the sign of a vacuum detector change. The scale packet and entire initial volume law are identical in both experiments. High-pair escape works for arbitrary initial scale packets and all endpoint phases. No fixed energy cap is imposed.

[Momentum recovery](GowdyVolumeUVInfer.md) uses probes transported from nearby slices. Composition and the prescribed one-pair law already imply conservation of momentum density for all states. The endpoint classification and both signs of volume change thus require no separate support assumption.

[A fixed-packet law](GowdyVolumeUVSpeed.md) gives the exact two-sided coefficient of the short-step probability change at every threshold. Every affine volume drift leaves the leading logarithmic rate unchanged. One band packet gives a divergent positive quotient at a prescribed threshold for all launches and finite endpoint rates.

[Vacuum loss](GowdyVolumeUVCusp.md) is linear in the absolute step to leading order, with exact coefficient $|k|e^{-A}/32$. The proof controls both signs and arbitrary step sequences. Scalar phases have no effect.

[The complete packet alternative](GowdyVolumeUVPacket.md) gives a strictly positive vacuum loss rate proportional to the first absolute moment of scale momentum, or an infinite rate if this moment diverges. No nonzero vacuum packet has a strong derivative at launch after any rephasing.

[Three readings on one orbit](GowdyVolumeUVSingle.md) give a single neutral excited preparation with two strict reversals and the same threshold probability at three distinct log areas, in any prescribed window. The argument uses different orders of the high-mode and short-step limits.

[Canonical shear](GowdyVolumeUVShear.md) removes the order-one creation term while shifting the geometric scale reading. The normal-order energy matches the divergent phase subtraction, and the two infinite radiation products are related by exact endpoint operators.

The [strong derivative of the sheared tower](GowdyVolumeUVDerivative.md) exists at launch on all finite squeezed words. Its vacuum velocity is orthogonal to the initial state with strictly positive finite squared norm proportional to $k^2 e^{-2A}$, with no radiation cutoff.

On the full signed momentum integral the [time-dependent frame](GowdyVolumeUVFrame.md) preserves every geometric threshold probability with the detector transported. For every affine origin the regular launch domain is dense.

The [global differentiability theorem](GowdyVolumeUVGlobal.md) gives a dense family of strong solutions transported onto the corresponding domain at every log area. The regular Hamiltonian defined by the velocity is symmetric and closable. Its weak equation determines every continuous history from one datum.

The [instantaneous Jacobi operator](GowdyVolumeUVRow.md) now specifies the dynamics independently of the propagator. Its closed symmetric graph determines every continuous weak orbit. One normalized strong solution in any prescribed nonempty momentum interval repeats a geometric threshold probability at three log areas.

The [self-adjointness proof](GowdyVolumeUVFrozen.md) uses complete auxiliary trajectories for the fixed coefficients. It works at every nonzero momentum and on the signed direct integral.

The [vacuum packet criterion](GowdyVolumeUVVacuum.md) identifies precisely the second momentum moment for differentiability and domain membership. The quadratic excitation coefficient is finite exactly there. Every physical norm derivative, even on excited states, obeys the instantaneous equation wherever it exists.

The [geometric volume law](GowdyVolumeUVGeo.md) of a regular-vacuum packet is its scalar Fourier law convolved with a reflected centered Gumbel variable. There is a sharp bound on interval concentration. Equal preparations distinguish different log areas, while two different preparations can give identical distributions.

[High-frequency pair coherence](GowdyVolumeUVCoh.md) recovers log area along each regularly prepared history for all propagations with the local oscillator action. Two bounded expectations suffice at each frequency. The disjoint instantaneous domains are dense in the unsheared representation, ruling out uniform discrimination over preparations.

A [binary record of the original field](GowdyVolumeUVField.md) recovers log area in probability for every fixed normalized preparation. Error control is uniform on compact families and bounded reading intervals. At every finite cutoff a change of preparation can nevertheless reproduce the entire record law at another area. The calibration depends on the representation, even with no particular dynamics.

[A single growing record](GowdyVolumeUVFieldRecord.md) recovers log area almost surely at every fixed slice from any normalized state in the balanced sector. Different areas have mutually singular record laws even with different preparations. No common finite length works for all preparations.

[The operator test](GowdyVolumeUVFieldClock.md) identifies the decoded distribution on arbitrary quantum histories with the spectral law of log area. All its projections are central relative to the field gates. Clock translations with any unitary dynamics change the reading, while the fixed-reference limit on the quotient is scalar.

[The field history](GowdyVolumeUVCommutant.md) at any set of slices accumulating at a reference has bounded commutant precisely the functions of signed momentum. A bounded observable in the instantaneous position algebra at all those slices must be scalar. The proof uses all strengths in the balanced sector.

[The forward prediction theorem](GowdyVolumeUVForecast.md) uses one field gate per harmonic and two binary interference settings. Agreement for all preparations on short future windows fixes the continuous calibration and dynamics up to endpoint phases depending on signed momentum.

[Global charge and measurement checks](GowdyCharge.md) identify all neutral occupation labels, construct the exact single-mode evolutions at nonzero charge, and prove that direct field measurements drive every fixed rank-one retention probability to zero.

[One additional volume probability](GowdyVolumeUVOneTest.md) per chosen interval, on a reference-dependent Gaussian preparation, fixes the remaining phase up to an overall scalar under the exact forward field hypotheses. The acceptance deficit bounds the fidelity loss on that preparation.

## Where to resume

Assemble the infinite evolution over all neutral charge profiles, then include the homogeneous momentum integral. Recheck what the field and volume data fail to distinguish once those extra degrees of freedom are present. The low-disturbance readout is also open.

## Other results saved at `c963265a`

For the marked positive metric law, the [ordered](GraphCurvature.md) and [skew](GraphSkew.md) rows have different obstructions. [Smearing](GraphSmearing.md) tests whether averaging removes them. [First-order currents](LapseFirst.md), [volume rescaling](LapseDress.md) and a [matching counterexample](LapseMatchNext.md) refine the hypotheses of the [two-lapse proof](LapsePair.md). These results concern a different representation from the Fourier forms.

In the reduced model the [uniform shear test](TorusShearUniform.md) uses one apparatus for a separated compact band and still requires reference durations. See also [autonomous records](TorusCanonicalAutonomous.md), [switching clocks](TorusCanonicalSwitch.md) and [coherent probes](TorusCanonicalShearGate.md).

## Verification boundary

Lean 4.24.0 incremental checks used `--trust=0 -DwarningAsError=true`. This checkpoint adds 1,957 registered Lean modules and 11,337 requested axiom reports since the December checkpoint. The curvature change required an incremental replay of all 470 affected modules with 2,625 axiom reports. New import roots were also checked together. The complete clean replay at `ae75aeea` passed 8,859 Lean files, 34,868 standard-only axiom reports, 23 exact scripts and 22 floating-point checks. A separate export at `d83c9b4c` replayed 897 additional files with the clean dependencies and unchanged earlier sources, bringing coverage to 9,756 files and 40,421 reports. Later modules have incremental checks. Independent physics review is pending.
