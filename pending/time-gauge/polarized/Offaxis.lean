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

theorem good_bounded {f : ℂ → ℂ} (h : Good f) : ∃ C, ∀ θ, ‖f (rim θ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h.continuousOn_ball
  exact ⟨C, fun θ => hC _ (rim_mem θ)⟩

/-- The weight of a choice of entries in the product of the lengths at the events. -/
noncomputable def weight (p : Fin n → ℂ → Bool → ℂ) (θ : Fin n → ℝ) (B : Fin n → Bool × Bool) : ℂ := ∏ i, (conj (p i (rim (θ i)) (B i).1) * p i (rim (θ i)) (B i).2)

theorem weight_integrable {p : Fin n → ℂ → Bool → ℂ} (hp : ∀ i a, Good fun z => p i z a) (B : Fin n → Bool × Bool) : Integrable (fun θ => weight p θ B) (turns n) := by
  choose C hC using fun i a => good_bounded (hp i a)
  have c : Continuous fun θ => weight p θ B := by
    unfold weight
    exact continuous_finset_prod _ fun i _ => (Complex.continuous_conj.comp ((hp i (B i).1).continuous.comp (continuous_apply i))).mul ((hp i (B i).2).continuous.comp (continuous_apply i))
  refine Integrable.of_bound c.aestronglyMeasurable (∏ i, (C i (B i).1 * C i (B i).2)) (Eventually.of_forall fun θ => ?_)
  rw [weight, norm_prod]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hC _ _ _) (hC _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hC _ _ 0))

/-- The average of the metric on the axis with a trial, at the distance `ρ` and the time `τ`. -/
noncomputable def average (m : Bool → Bool → ℝ → ℂ) (p : ℂ → Bool → ℂ) (ρ τ : ℝ) : ℂ := ∫ θ, form (fun a b => m a b (τ + ρ * Real.cos θ)) (p (rim θ)) ∂around

/-- The classical value of a product of lengths is the product of the averages. -/
theorem events_value {μ : Bool → Bool → ℝ → ℂ} (x : Fin n → ℝ × ℝ) (p : Fin n → ℂ → Bool → ℂ) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) :
    ∫ θ, ∑ B, weight p θ B * value μ (entries ord B (instants x θ)) ∂turns n = ∏ i, average (shaped μ) (p i) (x i).1 (x i).2 := by
  have univ : ord.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (full i)
  have v : ∀ θ B, value μ (entries ord B (instants x θ)) = ∏ i, shaped μ (B i).1 (B i).2 (instants x θ i) := fun θ B => by
    rw [value, entries, List.map_map, ← univ, List.prod_toFinset _ nd]
    rfl
  have e : ∀ θ, ∑ B, weight p θ B * value μ (entries ord B (instants x θ)) = ∏ i, form (fun a b => shaped μ a b ((x i).2 + (x i).1 * Real.cos (θ i))) (p i (rim (θ i))) := fun θ => by
    have f : ∀ i, form (fun a b => shaped μ a b ((x i).2 + (x i).1 * Real.cos (θ i))) (p i (rim (θ i))) = ∑ b : Bool × Bool, conj (p i (rim (θ i)) b.1) * p i (rim (θ i)) b.2 * shaped μ b.1 b.2 (instants x θ i) := fun i => by
      rw [form, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [instants]; ring
    simp only [f, v, weight]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun B _ => by rw [← Finset.prod_mul_distrib]
  simp only [e, average]
  exact turns_prod fun i φ => form (fun a b => shaped μ a b ((x i).2 + (x i).1 * Real.cos φ)) (p i (rim φ))

/-- **Products of lengths, observed on a state.** The length of a vector at the event `x i` is observed with the trial `p i`. The operators act in the order `ord`, and each metric operator stands between two dampings by `r`. The state belongs to the scale `c`, and the events are `c x i`. -/
noncomputable def lengths {r : ℝ} (hr : 1 / 2 < r) (c : ℝ) (p : Fin n → ℂ → Bool → ℂ) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u : Waves) : Space := ∫ θ, ∑ B, weight p θ B • into (meters hr c (entries ord B (instants x θ)) u) ∂turns n

/-- **At large scales all products of lengths at events are sharp**, in every state with a definite geometry. This holds for both polarizations. -/
theorem events {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ} (H : Solid S μ) {r : ℝ} (hr : 1 / 2 < r) (cont : ∀ a b, Continuous (μ a b)) {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) {p : Fin n → ℂ → Bool → ℂ} (hp : ∀ i a, Good fun z => p i z a) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => lengths hr c p x ord (S c κ) - (∏ i, average (shaped μ) (p i) (x i).1 (x i).2) • into (S c (κ + 2 * r * ord.length))) =o[atTop] size S := by
  have w := weighed (instants_continuous x).aestronglyMeasurable (events_free x hx) H hr cont bd ord nd (weight p) (weight_integrable hp) κ
  rwa [events_value x p nd full] at w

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

/-- **The curved spacetime away from the axis comes out of the quantum theory.** There are many waves, about `ν c` at the point `c ζ` for each pair `(ζ, ν)` in the list `L`. At each of the events `c x i` the length of a vector is observed with the trial that has the least value. Any product of these observables, in any order, only multiplies the state by a number, up to a rest that is small compared with the state. The number is the product of the lengths at the events in the curved spacetime, times the factor `e^{-2 r E}` for each length. The heights in these lengths obey the equation for cylinder waves, by `Pulses.height_waves`. -/
theorem geometry {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) (v : Fin n → Bool → ℂ) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) :
    Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖lengths hr c (fun i => bestAt L (x i) (v i)) x ord (crest (waves c L)) - (((∏ i, span L (x i) (v i) : ℝ) : ℂ) * (Real.exp (-(2 * r * ord.length * energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0) := by
  have pos : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1
  have s := spacetime ξ0 hL (instants_continuous x).aestronglyMeasurable (events_free x hx) hr ord nd (weight fun i => bestAt L (x i) (v i)) (weight_integrable fun i a => (best_good pos (x i) (v i)).good a)
  rw [events_value x _ nd full] at s
  simp only [best_value pos] at s
  rw [Complex.ofReal_prod]
  exact s
end pulse

#print axioms cos_rare
#print axioms instants_continuous
#print axioms instant_rare
#print axioms events_free
#print axioms turns_prod
#print axioms good_bounded
#print axioms weight_integrable
#print axioms events_value
#print axioms events
#print axioms best_good
#print axioms best_value
#print axioms span_least
#print axioms geometry
end Offaxis
