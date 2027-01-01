import Veil
import Drum
import Unowned

/- **The geometry at an event away from the axis.** For weak waves it is the average of the geometry on the axis with the weight of `Rim`. This weight has sharp ends, so no operator belongs to it. Behind a haze of more than half a unit there is one. It is symmetric and positive, it moves with time, its mean values obey the equation of waves on a cylinder, and its spread in empty space goes to zero when one looks more coarsely. -/
namespace Events
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Meek Blur Lone Cuts Haze Grain Grasp Averages Torn Rim Veil Observe
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Real

variable {f : ℝ → ℝ} {ε ρ : ℝ}

theorem blend_exists (fi : Integrable f) (a b : Bool) (v u : Deep (1 / 2)) : Integrable fun w : ℝ => (f w : ℂ) * metric w a b v u := by
  obtain ⟨c, C, hC⟩ := metric_tame a b v u
  refine (fi.norm.mul_const C).mono' (fi.ofReal.aestronglyMeasurable.mul c.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

theorem blend_add (fi : Integrable f) (a b : Bool) (v u u' : Deep (1 / 2)) : blend f a b v (u + u') = blend f a b v u + blend f a b v u' := by
  rw [blend, blend, blend, ← integral_add (blend_exists fi a b v u) (blend_exists fi a b v u')]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_add, mul_add])

theorem blend_smul (f : ℝ → ℝ) (a b : Bool) (v u : Deep (1 / 2)) (k : ℂ) : blend f a b v (k • u) = k * blend f a b v u := by
  rw [blend, blend, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_smul]; ring)

theorem blend_add_left (fi : Integrable f) (a b : Bool) (v v' u : Deep (1 / 2)) : blend f a b (v + v') u = blend f a b v u + blend f a b v' u := by
  rw [← blend_conj, blend_add fi, map_add, blend_conj, blend_conj]

theorem blend_smul_left (f : ℝ → ℝ) (a b : Bool) (v u : Deep (1 / 2)) (k : ℂ) : blend f a b (k • v) u = conj k * blend f a b v u := by
  rw [← blend_conj, blend_smul, map_mul, blend_conj]

/-- **Mean values are enough.** A linear map with the mean values of the average has all its matrix elements. -/
theorem polar (fi : Integrable f) (a b : Bool) (R : ℝ) (T : Deep (1 / 2) →ₗ[ℂ] Space) (h : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, T u⟫_ℂ = blend f a b u u) (u v : Deep (1 / 2)) (hu : u.1 ∈ Deep R) (hv : v.1 ∈ Deep R) : ⟪into u.1, T v⟫_ℂ = blend f a b u v := by
  let S : Deep (1 / 2) → Deep (1 / 2) → ℂ := fun u v => ⟪into u.1, T v⟫_ℂ - blend f a b u v
  have add1 : ∀ u u' v, S (u + u') v = S u v + S u' v := fun u u' v => by
    show ⟪into (u.1 + u'.1), T v⟫_ℂ - _ = _
    rw [map_add, inner_add_left, blend_add_left fi]
    ring
  have add2 : ∀ u v v', S u (v + v') = S u v + S u v' := fun u v v' => by
    show ⟪into u.1, T (v + v')⟫_ℂ - _ = _
    rw [map_add, inner_add_right, blend_add fi]
    ring
  have mul1 : ∀ (k : ℂ) u v, S (k • u) v = conj k * S u v := fun k u v => by
    show ⟪into (k • u.1), T v⟫_ℂ - _ = _
    rw [map_smul, inner_smul_left, blend_smul_left]
    ring
  have mul2 : ∀ (k : ℂ) u v, S u (k • v) = k * S u v := fun k u v => by
    show ⟪into u.1, T (k • v)⟫_ℂ - _ = _
    rw [map_smul, inner_smul_right, blend_smul]
    ring
  have z : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → S u u = 0 := fun u hu => sub_eq_zero.mpr (h u hu)
  have z1 := z (u + v) ((Deep R).add_mem hu hv)
  have z2 := z (u + Complex.I • v) ((Deep R).add_mem hu ((Deep R).smul_mem _ hv))
  rw [add1, add2, add2, z u hu, z v hv] at z1
  rw [add1, add2, add2, mul1, mul1, mul2, mul2, z u hu, z v hv, Complex.conj_I] at z2
  have : S u v = 0 := by linear_combination (1 / 2) * z1 - (Complex.I / 2) * z2 + (1 / 2) * (S u v - S v u) * Complex.I_sq
  exact sub_eq_zero.mp this

theorem void_deep (R : ℝ) : void.1 ∈ Deep R := empty_deep R

/-- **No operator belongs to an average with sharp ends**, for every entry of the metric and for weights of any sign. -/
theorem no_cut (fi : Integrable f) (some : ¬f =ᵐ[volume] 0) {p q : ℝ} (pq : p < q) (fz : ∀ t ∈ Ioo p q, f t = 0) (a b : Bool) (R : ℝ) (T : Deep (1 / 2) →ₗ[ℂ] Space) :
    ¬∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, T u⟫_ℂ = blend f a b u u := fun h => by
  have z := no_sharp_ends (g := fun t => (f t : ℂ)) fi.ofReal pq (fun t ht => by simp only [fz t ht, Complex.ofReal_zero]) a b R (T void) fun u hu => polar fi a b R T h u void hu (void_deep R)
  refine some (z.mono fun t ht => ?_)
  have : ((f t : ℝ) : ℂ) = 0 := ht
  exact_mod_cast this

/-- **No operator belongs to an instant on the axis that is hazy by half a unit or less.** -/
theorem no_instant (e0 : 0 < ε) (e : ε ≤ 1 / 2) (τ : ℝ) (a b : Bool) (R : ℝ) (T : Deep (1 / 2) →ₗ[ℂ] Space) :
    ¬∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, T u⟫_ℂ = blend (haze ε τ) a b u u := fun h =>
  too_fine a b e0 e τ R (T void) fun u hu => polar (haze_integrable e0 τ) a b R T h u void hu (void_deep R)

/-- The weight of the event at the distance `ρ` and the time `τ`, behind a haze of the width `ε`. -/
noncomputable def event (ε ρ τ : ℝ) : ℝ → ℝ := veil (rim ρ τ) ε

theorem veil_integrable {g : ℝ → ℝ} (gi : Integrable g) (e0 : 0 < ε) : Integrable (veil g ε) := (veil_soft gi le_rfl e0).integrable le_rfl

theorem event_integrable (e0 : 0 < ε) (r0 : 0 < ρ) (τ : ℝ) : Integrable (event ε ρ τ) := veil_integrable (rim_integrable r0 τ) e0

/-- **No operator belongs to an event that is sharp.** -/
theorem no_sharp_event (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (R : ℝ) (T : Deep (1 / 2) →ₗ[ℂ] Space) :
    ¬∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, T u⟫_ℂ = blend (rim ρ τ) a b u u := by
  refine no_cut (rim_integrable r0 τ) (fun z => ?_) (p := τ + ρ) (q := τ + ρ + 1) (by linarith) (fun t ht => rim_outside ht.1) a b R T
  have := rim_total r0 τ
  rw [integral_congr_ae z] at this
  simp at this

/-- **No operator belongs to an event behind a haze of less than half a unit.** -/
theorem no_event (e0 : 0 < ε) (e : ε < 1 / 2) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (R : ℝ) (T : Deep (1 / 2) →ₗ[ℂ] Space) :
    ¬∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, T u⟫_ℂ = blend (event ε ρ τ) a b u u := fun h => by
  have z := too_thin (rim_integrable r0 τ) (p := τ + ρ) (q := τ + ρ + 1) (by linarith) (fun t ht => rim_outside ht.1) e0 e a b R (T void) fun u hu => polar (event_integrable e0 r0 τ) a b R T h u void hu (void_deep R)
  have := rim_total r0 τ
  rw [integral_congr_ae z] at this
  simp at this

/-- A height between half a unit and the width of the haze. -/
noncomputable def mid (ε : ℝ) : ℝ := (ε + 1 / 2) / 2

theorem mid_low (e : 1 / 2 < ε) : 1 / 2 < mid ε := by rw [mid]; linarith
theorem mid_high (e : 1 / 2 < ε) : mid ε < ε := by rw [mid]; linarith

/-- **The geometry at an event behind a haze of more than half a unit is an operator.** -/
noncomputable def geometry (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) : ground (mid ε) →ₗ[ℂ] Space :=
  smear (mid_low e) (veil_soft (rim_integrable r0 τ) (by linarith [mid_low e]) (mid_high e)) a b

theorem geometry_inner (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (v : Deep (1 / 2)) (u : ground (mid ε)) : ⟪among v, geometry e r0 τ a b u⟫_ℂ = blend (event ε ρ τ) a b v u.1 := smear_inner _ _ a b v u

theorem geometry_swap (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) : geometry e r0 τ a b = geometry e r0 τ b a := smear_swap _ _ a b

theorem geometry_symmetric (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (v u : ground (mid ε)) : ⟪geometry e r0 τ a b v, among u.1⟫_ℂ = ⟪among v.1, geometry e r0 τ a b u⟫_ℂ := smear_symmetric _ _ a b v u

theorem veil_nonneg {g : ℝ → ℝ} (g0 : ∀ t, 0 ≤ g t) (e0 : 0 < ε) (t : ℝ) : 0 ≤ veil g ε t := integral_nonneg fun c => mul_nonneg (g0 c) (haze_pos e0 c t).le

theorem haze_high (e0 : 0 < ε) (c t : ℝ) : haze ε c t ≤ ε / π * (ε ^ 2)⁻¹ := by
  rw [haze]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (t - c)])) (by positivity)

theorem haze_swap (ε c t : ℝ) : haze ε c t = haze ε t c := by rw [haze, haze, show (t - c) ^ 2 = (c - t) ^ 2 by ring]

/-- The weight of an event is positive at every instant: the haze has no ends. -/
theorem event_pos (e0 : 0 < ε) (r0 : 0 < ρ) (τ t : ℝ) : 0 < event ε ρ τ t := by
  have i : Integrable fun c => rim ρ τ c * haze ε c t := by
    refine ((rim_integrable r0 τ).norm.mul_const (ε / π * (ε ^ 2)⁻¹)).mono' ((rim_measurable ρ τ).aestronglyMeasurable.mul (by simp only [haze_swap ε _ t]; exact (haze_continuous e0 t).aestronglyMeasurable)) (Eventually.of_forall fun c => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_of_nonneg (haze_pos e0 c t).le]; exact haze_high e0 c t) (norm_nonneg _)
  show 0 < ∫ c, rim ρ τ c * haze ε c t
  rw [integral_pos_iff_support_of_nonneg (fun c => mul_nonneg (rim_nonneg _ _ _) (haze_pos e0 c t).le) i]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (τ - ρ) (τ + ρ)) fun c hc => ?_)
  · rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  · have : 0 < ρ ^ 2 - (c - τ) ^ 2 := by nlinarith [hc.1, hc.2]
    have := Real.sqrt_pos.mpr this
    show rim ρ τ c * haze ε c t ≠ 0
    rw [rim, if_pos hc]
    exact mul_ne_zero (by positivity) (haze_pos e0 c t).ne'

#print axioms blend_exists
#print axioms blend_add
#print axioms blend_smul
#print axioms blend_add_left
#print axioms blend_smul_left
#print axioms polar
#print axioms void_deep
#print axioms no_cut
#print axioms no_instant
#print axioms veil_integrable
#print axioms event_integrable
#print axioms no_sharp_event
#print axioms no_event
#print axioms mid_low
#print axioms mid_high
#print axioms geometry_inner
#print axioms geometry_swap
#print axioms geometry_symmetric
#print axioms veil_nonneg
#print axioms haze_high
#print axioms haze_swap
#print axioms event_pos
end Events
