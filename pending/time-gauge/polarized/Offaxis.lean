import Pulses

/- **The curved spacetime at all distances from the axis, out of the quantum theory.** An event has a distance `ρ` from the axis and a time `τ`. The length of a vector at an event is observed with a trial of `Least`: it is an average of the metric operators on the axis at the instants `τ + ρ cos θ`. This file proves that products of such observables, for any number of events and in any order, are sharp at large scales. With the best trial the value is the length in the curved spacetime at the event. -/
namespace Offaxis
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Weber Crossed Coherent Words Reversed Large Firm Weighed Fleet Least Pulses
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ}

/-- A cosine takes each value only at rare angles. -/
theorem cos_rare (k : ℝ) : (volume : Measure ℝ) {θ | Real.cos θ = k} = 0 := by
  by_cases h : ∃ y, Real.cos y = k
  · obtain ⟨y, rfl⟩ := h
    have sub : {θ | Real.cos θ = Real.cos y} ⊆ (Set.range fun m : ℤ => 2 * m * Real.pi + y) ∪ Set.range fun m : ℤ => 2 * m * Real.pi - y := fun θ hθ => by
      obtain ⟨m, e | e⟩ := Real.cos_eq_cos_iff.mp (Eq.symm hθ)
      · exact Or.inl ⟨m, e.symm⟩
      · exact Or.inr ⟨m, e.symm⟩
    exact (((Set.countable_range _).union (Set.countable_range _)).mono sub).measure_zero _
  · have : {θ | Real.cos θ = k} = ∅ := Set.eq_empty_of_forall_notMem fun θ hθ => h ⟨θ, hθ⟩
    rw [this, measure_empty]

/-- The angles of several events. -/
noncomputable def turns (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => around

instance : IsProbabilityMeasure (turns n) := by unfold turns; infer_instance

/-- The instants on the axis that belong to the angles. The event `x i` has the distance `(x i).1` and the time `(x i).2`. -/
noncomputable def instants (x : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (i : Fin n) : ℝ := (x i).2 + (x i).1 * Real.cos (θ i)

theorem instants_continuous (x : Fin n → ℝ × ℝ) : Continuous (instants x) := continuous_pi fun i => continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_apply i)))

theorem instant_rare {ρ : ℝ} (r0 : ρ ≠ 0) (τ s : ℝ) : ∀ᵐ θ ∂around, s ≠ τ + ρ * Real.cos θ := by
  suffices h : ∀ᵐ θ ∂(volume : Measure ℝ), s ≠ τ + ρ * Real.cos θ from around_small.ae_le h
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) (cos_rare ((s - τ) / ρ))
  have h : s = τ + ρ * Real.cos θ := not_not.mp hθ
  show Real.cos θ = _
  rw [h]
  field_simp
  ring

/-- **Events away from the axis have no preferred instants.** -/
theorem events_free (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) : Free (turns n) (instants x) := by
  have other : ∀ (s : ℝ) (j : Fin n), ∀ᵐ θ ∂turns n, s ≠ instants x θ j := fun s j => by
    have := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => around) j).ae (instant_rare (hx j) (x j).2 s)
    exact this
  constructor
  · have pair : ∀ i j, i ≠ j → ∀ᵐ θ ∂turns n, instants x θ i ≠ instants x θ j := fun i j ij => by
      rcases n with _ | n
      · exact i.elim0
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ij.symm
      have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => around) i
      let A : Set (ℝ × (Fin n → ℝ)) := {q | (x i).2 + (x i).1 * Real.cos q.1 = (x (i.succAbove k)).2 + (x (i.succAbove k)).1 * Real.cos (q.2 k)}
      have mA : MeasurableSet A := by
        refine (isClosed_eq ?_ ?_).measurableSet
        · exact continuous_const.add (continuous_const.mul (Real.continuous_cos.comp continuous_fst))
        · exact continuous_const.add (continuous_const.mul (Real.continuous_cos.comp ((continuous_apply k).comp continuous_snd)))
      have z : (around.prod (Measure.pi fun _ : Fin n => around)) A = 0 := by
        rw [Measure.measure_prod_null mA]
        refine Eventually.of_forall fun a => ?_
        have := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => around) k).ae (instant_rare (hx (i.succAbove k)) (x (i.succAbove k)).2 ((x i).2 + (x i).1 * Real.cos a))
        rw [ae_iff] at this
        simpa using this
      have z' := mp.measure_preimage mA.nullMeasurableSet
      rw [z] at z'
      rw [ae_iff]
      refine measure_mono_null (fun θ hθ => ?_) z'
      exact not_not.mp hθ
    have all : ∀ᵐ θ ∂turns n, ∀ i j, i ≠ j → instants x θ i ≠ instants x θ j := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases ij : i = j
      · exact Eventually.of_forall fun θ h => absurd ij h
      · filter_upwards [pair i j ij] with θ h _ using h
    filter_upwards [all] with θ h i j e
    by_contra ne
    exact h i j ne e
  · exact Eventually.of_forall fun θ => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => other _ j

/-- An average over independent angles is a product of averages. -/
theorem turns_prod (f : Fin n → ℝ → ℂ) : ∫ θ, ∏ i, f i (θ i) ∂turns n = ∏ i, ∫ θ, f i θ ∂around := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih, ← integral_prod_mul, turns, ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => around) 0).symm).integral_comp']
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero]
    rfl

/-- The weight of a choice of entries in a product of `n` averages. The average with the number `i` has the weight `q i`, which depends on the angle and on the entry. -/
noncomputable def weight (q : Fin n → ℝ → Bool × Bool → ℂ) (θ : Fin n → ℝ) (B : Fin n → Bool × Bool) : ℂ := ∏ i, q i (θ i) (B i)

/-- A continuous function of the angles has an average. -/
theorem turns_averaged {E : Type*} [NormedAddCommGroup E] {f : (Fin n → ℝ) → E} (h : Continuous f) : Integrable f (turns n) := by
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (2 * Real.pi)
  have cK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := cK.exists_bound_of_continuousOn h.continuousOn
  have one : ∀ᵐ θ ∂around, θ ∈ Set.Icc 0 (2 * Real.pi) := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ using Set.Ioc_subset_Icc_self hθ
  have all : ∀ᵐ θ ∂turns n, θ ∈ K := by
    have : ∀ᵐ θ ∂turns n, ∀ i, θ i ∈ Set.Icc 0 (2 * Real.pi) := ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => around) i).ae one
    filter_upwards [this] with θ hθ i _ using hθ i
  exact Integrable.of_bound h.aestronglyMeasurable C (all.mono fun θ hθ => hC θ hθ)

theorem weight_continuous {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) (B : Fin n → Bool × Bool) : Continuous fun θ => weight q θ B := continuous_finset_prod _ fun i _ => (hq i (B i)).comp (continuous_apply i)

/-- The average of the metric on the axis with a weight, at the distance `ρ` and the time `τ`. -/
noncomputable def against (m : Bool → Bool → ℝ → ℂ) (q : ℝ → Bool × Bool → ℂ) (ρ τ : ℝ) : ℂ := ∫ φ, ∑ b, q φ b * m b.1 b.2 (τ + ρ * Real.cos φ) ∂around

/-- The classical value of a product of averages is the product of the values. -/
theorem products_value {μ : Bool → Bool → ℝ → ℂ} (x : Fin n → ℝ × ℝ) (q : Fin n → ℝ → Bool × Bool → ℂ) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) :
    ∫ θ, ∑ B, weight q θ B * value μ (entries ord B (instants x θ)) ∂turns n = ∏ i, against (shaped μ) (q i) (x i).1 (x i).2 := by
  have univ : ord.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (full i)
  have v : ∀ θ B, value μ (entries ord B (instants x θ)) = ∏ i, shaped μ (B i).1 (B i).2 (instants x θ i) := fun θ B => by
    rw [value, entries, List.map_map, ← univ, List.prod_toFinset _ nd]
    rfl
  have e : ∀ θ, ∑ B, weight q θ B * value μ (entries ord B (instants x θ)) = ∏ i, ∑ b, q i (θ i) b * shaped μ b.1 b.2 ((x i).2 + (x i).1 * Real.cos (θ i)) := fun θ => by
    simp only [v, weight]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun B _ => Finset.prod_mul_distrib.symm
  simp only [e, against]
  exact turns_prod fun i φ => ∑ b, q i φ b * shaped μ b.1 b.2 ((x i).2 + (x i).1 * Real.cos φ)

/-- **Products of averages, observed on a state.** The average with the number `i` belongs to the event `x i` and has the weight `q i`. The operators act in the order `ord`, and each metric operator stands between two dampings by `r`. The state belongs to the scale `c`, and the events are `c x i`. -/
noncomputable def products {r : ℝ} (hr : 1 / 2 < r) (c : ℝ) (q : Fin n → ℝ → Bool × Bool → ℂ) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u : Waves) : Space := ∫ θ, ∑ B, weight q θ B • into (meters hr c (entries ord B (instants x θ)) u) ∂turns n

/-- **At large scales all products of averages at events are sharp**, in every state with a definite geometry. This holds for both polarizations. -/
theorem products_sharp {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ} (H : Solid S μ) {r : ℝ} (hr : 1 / 2 < r) (cont : ∀ a b, Continuous (μ a b)) {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => products hr c q x ord (S c κ) - (∏ i, against (shaped μ) (q i) (x i).1 (x i).2) • into (S c (κ + 2 * r * ord.length))) =o[atTop] size S := by
  have w := weighed (instants_continuous x).aestronglyMeasurable (events_free x hx) H hr cont bd ord nd (weight q) (fun B => turns_averaged (weight_continuous hq B)) κ
  rwa [products_value x q nd full] at w

/-- The weight that belongs to a trial. -/
noncomputable def trial (p : ℂ → Bool → ℂ) (φ : ℝ) (b : Bool × Bool) : ℂ := conj (p (rim φ) b.1) * p (rim φ) b.2

theorem trial_continuous {p : ℂ → Bool → ℂ} (hp : ∀ a, Good fun z => p z a) (b : Bool × Bool) : Continuous fun φ => trial p φ b := (Complex.continuous_conj.comp (hp b.1).continuous).mul (hp b.2).continuous

/-- The average of the metric on the axis with a trial, at the distance `ρ` and the time `τ`. -/
noncomputable def average (m : Bool → Bool → ℝ → ℂ) (p : ℂ → Bool → ℂ) (ρ τ : ℝ) : ℂ := ∫ θ, form (fun a b => m a b (τ + ρ * Real.cos θ)) (p (rim θ)) ∂around

theorem average_trial (m : Bool → Bool → ℝ → ℂ) (p : ℂ → Bool → ℂ) (ρ τ : ℝ) : against m (trial p) ρ τ = average m p ρ τ := by
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only [form, trial]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Products of lengths, observed on a state.** The length of a vector at the event `x i` is observed with the trial `p i`. -/
noncomputable def lengths {r : ℝ} (hr : 1 / 2 < r) (c : ℝ) (p : Fin n → ℂ → Bool → ℂ) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u : Waves) : Space := products hr c (fun i => trial (p i)) x ord u

/-- **At large scales all products of lengths at events are sharp**, in every state with a definite geometry. -/
theorem events {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ} (H : Solid S μ) {r : ℝ} (hr : 1 / 2 < r) (cont : ∀ a b, Continuous (μ a b)) {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) {p : Fin n → ℂ → Bool → ℂ} (hp : ∀ i a, Good fun z => p i z a) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => lengths hr c p x ord (S c κ) - (∏ i, average (shaped μ) (p i) (x i).1 (x i).2) • into (S c (κ + 2 * r * ord.length))) =o[atTop] size S := by
  have w := products_sharp H hr cont bd x hx (fun i b => trial_continuous (hp i) b) nd full κ
  simpa only [average_trial] using w

/-- The length of a vector at an event of the curved spacetime. -/
noncomputable def span (L : List (ℂ × ℝ)) (x : ℝ × ℝ) (v : Bool → ℂ) : ℝ := ‖v false‖ ^ 2 * Real.exp (height L x.1 x.2) + ‖v true‖ ^ 2 * Real.exp (-height L x.1 x.2)

/-- The best trial for the vector `v` at the event `x`. -/
noncomputable def bestAt (L : List (ℂ × ℝ)) (x : ℝ × ℝ) (v : Bool → ℂ) : ℂ → Bool → ℂ := best (lead L x.1 x.2 (-1)) v

section pulse
variable {L : List (ℂ × ℝ)}

theorem best_good (hL : ∀ p ∈ L, 0 < p.1.re) (x : ℝ × ℝ) (v : Bool → ℂ) : Trial (bestAt L x v) v := best_trial (pulse_split x.1 x.2 hL) v

theorem best_value (hL : ∀ p ∈ L, 0 < p.1.re) (x : ℝ × ℝ) (v : Bool → ℂ) : average (shaped (tones L)) (bestAt L x v) x.1 x.2 = (span L x v : ℂ) := (reached (pulse_split x.1 x.2 hL) v).trans (form_place x.1 x.2 L v)

/-- No trial gives less than the length in the curved spacetime. -/
theorem span_least (hL : ∀ p ∈ L, 0 < p.1.re) (x : ℝ × ℝ) (v : Bool → ℂ) {q : ℂ → Bool → ℂ} (hq : Trial q v) : span L x v ≤ (average (shaped (tones L)) q x.1 x.2).re := (least_height x.1 x.2 hL v).2 ⟨q, hq, rfl⟩

/-- **All products of averages at events are sharp in the state with many waves.** The number is the product of the averages of the classical metric, times the factor `e^{-2 r E}` for each average. -/
theorem products_many {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) :
    Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖products hr c q x ord (crest (waves c L)) - ((∏ i, against (shaped (tones L)) (q i) (x i).1 (x i).2) * (Real.exp (-(2 * r * ord.length * energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0) := by
  have s := spacetime ξ0 hL (instants_continuous x).aestronglyMeasurable (events_free x hx) hr ord nd (weight q) (fun B => turns_averaged (weight_continuous hq B))
  rwa [products_value x q nd full] at s

/-- **The curved spacetime away from the axis comes out of the quantum theory.** There are many waves, about `ν c` at the point `c ζ` for each pair `(ζ, ν)` in the list `L`. At each of the events `c x i` the length of a vector is observed with the trial that has the least value. Any product of these observables, in any order, only multiplies the state by a number, up to a rest that is small compared with the state. The number is the product of the lengths at the events in the curved spacetime, times the factor `e^{-2 r E}` for each length. The heights in these lengths obey the equation for cylinder waves, by `Pulses.height_waves`. -/
theorem geometry {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) (v : Fin n → Bool → ℂ) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) :
    Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖lengths hr c (fun i => bestAt L (x i) (v i)) x ord (crest (waves c L)) - (((∏ i, span L (x i) (v i) : ℝ) : ℂ) * (Real.exp (-(2 * r * ord.length * energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0) := by
  have pos : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1
  have s := products_many ξ0 hL hr x hx (fun i b => trial_continuous (best_good pos (x i) (v i)).good b) nd full
  simp only [average_trial, best_value pos] at s
  rw [Complex.ofReal_prod]
  exact s
end pulse

#print axioms cos_rare
#print axioms instants_continuous
#print axioms instant_rare
#print axioms events_free
#print axioms turns_prod
#print axioms turns_averaged
#print axioms weight_continuous
#print axioms products_value
#print axioms products_sharp
#print axioms trial_continuous
#print axioms average_trial
#print axioms events
#print axioms best_good
#print axioms best_value
#print axioms span_least
#print axioms products_many
#print axioms geometry
end Offaxis
