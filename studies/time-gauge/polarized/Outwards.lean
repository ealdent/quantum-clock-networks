import Events
import Mathlib.Analysis.Complex.RealDeriv

/- **What the geometry at the events is like.** In empty space it is flat on average. Every direction has a positive length in every state. Waiting moves the events in time. The mean values obey the equation of waves on a cylinder, with the geometry on the axis as the value at the distance zero. The spread in empty space is at most the spread on the axis. -/
namespace Outwards
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Meek Blur Lone Cuts Haze Grain Grasp Averages Torn Rim Veil Observe Events Drum
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Real

variable {ε ρ : ℝ}

theorem empty_one : ⟪into empty, into empty⟫_ℂ = 1 := by
  rw [into.inner_map_map, inner_self_eq_norm_sq_to_K, empty_length]
  simp

theorem event_total (e0 : 0 < ε) (r0 : 0 < ρ) (τ : ℝ) : ∫ t, event ε ρ τ t = 1 := by
  have h := veil_swap (rim_integrable r0 τ) e0 (m := fun _ => 1) continuous_const (C := 1) fun _ => by simp
  have o : ∀ c, ∫ w, (haze ε c w : ℂ) = 1 := fun c => by rw [show ∫ w, (haze ε c w : ℂ) = ((∫ w, haze ε c w : ℝ) : ℂ) from integral_ofReal, haze_total e0, Complex.ofReal_one]
  simp only [mul_one, o] at h
  rw [show ∫ w, (veil (rim ρ τ) ε w : ℂ) = ((∫ w, veil (rim ρ τ) ε w : ℝ) : ℂ) from integral_ofReal, show ∫ w, (rim ρ τ w : ℂ) = ((∫ w, rim ρ τ w : ℝ) : ℂ) from integral_ofReal, rim_total r0] at h
  exact_mod_cast h

/-- **In empty space the geometry is flat at every event**, on average. -/
theorem event_flat (e0 : 0 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) : blend (event ε ρ τ) a b void void = if a = b then 1 else 0 := by
  have one : ⟪empty, empty⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, empty_length]; simp
  have m : ∀ w, metric w a b void void = if a = b then 1 else 0 := fun w => by
    simp only [metric, void, feel_empty]
    cases a <;> cases b <;> simp [one]
  simp only [blend, m]
  rw [integral_mul_const, show ∫ w, (event ε ρ τ w : ℂ) = ((∫ w, event ε ρ τ w : ℝ) : ℂ) from integral_ofReal, event_total e0 r0, Complex.ofReal_one, one_mul]

/-- **Every direction has a positive length at every event**, in every state that is damped by more than one and a half units. -/
theorem event_lengths (e0 : 0 < ε) (r0 : 0 < ρ) (τ : ℝ) {u : Deep (1 / 2)} (deep : u.1 ∈ Deep (3 / 2)) (u0 : u ≠ 0) {x : Bool → ℝ} (x0 : x ≠ 0) :
    0 < (∑ a, ∑ b, (x a * x b : ℂ) * blend (event ε ρ τ) a b u u).re := by
  have int : ∀ a b, Integrable fun w : ℝ => event ε ρ τ w * shape w u a b := fun a b => by
    refine (Complex.reCLM.integrable_comp (blend_exists (event_integrable e0 r0 τ) a b u u)).congr (Eventually.of_forall fun w => ?_)
    show ((event ε ρ τ w : ℂ) * metric w a b u u).re = _
    rw [Complex.re_ofReal_mul]
    rfl
  have one : ∀ a b, blend (event ε ρ τ) a b u u = ((∫ w, event ε ρ τ w * shape w u a b : ℝ) : ℂ) := fun a b => by
    rw [blend]
    refine Eq.trans ?_ integral_ofReal
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [shape_real]; push_cast; rfl)
  have all : (∑ a, ∑ b, (x a * x b : ℂ) * blend (event ε ρ τ) a b u u).re = ∫ w, event ε ρ τ w * ∑ a, ∑ b, x a * shape w u a b * x b := by
    have r : (∑ a, ∑ b, (x a * x b : ℂ) * blend (event ε ρ τ) a b u u) = ((∑ a, ∑ b, x a * x b * ∫ w, event ε ρ τ w * shape w u a b : ℝ) : ℂ) := by
      simp only [one]
      push_cast
      rfl
    rw [r, Complex.ofReal_re]
    simp only [← integral_const_mul]
    rw [Finset.sum_congr rfl fun a _ => (integral_finset_sum _ fun b _ => (int a b).const_mul _).symm, ← integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => (int a b).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Fintype.sum_bool]
    ring
  rw [all]
  have pos : ∀ w, 0 < event ε ρ τ w * ∑ a, ∑ b, x a * shape w u a b * x b := fun w => mul_pos (event_pos e0 r0 τ w) (shape_pos w u deep u0 x0)
  have i : Integrable fun w => event ε ρ τ w * ∑ a, ∑ b, x a * shape w u a b * x b := by
    have := integrable_finset_sum Finset.univ fun a _ => integrable_finset_sum Finset.univ fun b _ => (int a b).const_mul (x a * x b)
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Fintype.sum_bool]
    ring
  rw [integral_pos_iff_support_of_nonneg (fun w => (pos w).le) i, show Function.support (fun w => event ε ρ τ w * ∑ a, ∑ b, x a * shape w u a b * x b) = Set.univ from Set.eq_univ_of_forall fun w => (pos w).ne']
  simp

theorem event_moves (ε ρ τ s w : ℝ) : event ε ρ (τ + s) (w + s) = event ε ρ τ w := by
  show ∫ c, rim ρ (τ + s) c * haze ε c (w + s) = ∫ c, rim ρ τ c * haze ε c w
  rw [← integral_add_right_eq_self (fun c => rim ρ (τ + s) c * haze ε c (w + s)) s]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have h : haze ε (c + s) (w + s) = haze ε c w := by simp only [haze, add_sub_add_right_eq_sub]
  have r : rim ρ (τ + s) (c + s) = rim ρ τ c := by
    have m : c + s ∈ Ioo (τ + s - ρ) (τ + s + ρ) ↔ c ∈ Ioo (τ - ρ) (τ + ρ) := by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [rim, m, add_sub_add_right_eq_sub]
  simp only [h, r]

/-- **Waiting moves the events**: to wait for the time `s` and look at the event at the time `τ` is to look at the event at the time `τ + s`. -/
theorem event_time (ε ρ τ s : ℝ) (a b : Bool) (v u : Deep (1 / 2)) : blend (event ε ρ τ) a b ⟨pass s v.1, pass_deep s v.2⟩ ⟨pass s u.1, pass_deep s u.2⟩ = blend (event ε ρ (τ + s)) a b v u := by
  rw [blend, blend, ← integral_add_right_eq_self (fun w : ℝ => (event ε ρ (τ + s) w : ℂ) * metric w a b v u) s]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [event_moves, Metric.carried])

/-- A vector is as long as its overlaps with a dense set say. -/
theorem dense_length {y : Space} {M : ℝ} (h : ∀ v : Deep (1 / 2), ‖⟪among v, y⟫_ℂ‖ ≤ M * ‖v.1‖) : ‖y‖ ≤ M := by
  have all : ∀ z : Space, ‖⟪z, y⟫_ℂ‖ ≤ M * ‖z‖ := fun z => among_dense.induction_on (p := fun z => ‖⟪z, y⟫_ℂ‖ ≤ M * ‖z‖) z (isClosed_le (by fun_prop) (by fun_prop)) fun v => by
    show ‖⟪among v, y⟫_ℂ‖ ≤ M * ‖among v‖
    rw [among.norm_map]
    exact h v
  by_cases y0 : y = 0
  · have := all y
    have e := h 0
    rw [y0, norm_zero]
    by_contra n
    have m : M < 0 := not_le.mp n
    have b := h ⟨empty, empty_deep _⟩
    rw [show ‖(⟨empty, empty_deep _⟩ : Deep (1 / 2)).1‖ = 1 from empty_length, mul_one] at b
    linarith [norm_nonneg (⟪among ⟨empty, empty_deep _⟩, y⟫_ℂ)]
  · have p : 0 < ‖y‖ := norm_pos_iff.mpr y0
    have := all y
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at this
    exact le_of_mul_le_mul_right this p

/-- Empty space among the states of the averages. -/
noncomputable def calm (σ : ℝ) : ground σ := ⟨void, empty_deep _⟩

/-- **The spread at an event** in empty space is at most the spread on the axis behind the same haze. It goes to zero for wide hazes: from far enough the geometry of empty space is sharp at every event. -/
theorem event_spread (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) :
    ‖geometry e r0 τ a b (calm (mid ε)) - (if a = b then (1 : ℂ) else 0) • into empty‖ ^ 2 ≤ if a = b then 1 / (2 * ε - 1) else 2 * ε / ((2 * ε) ^ 2 - 1) := by
  let k : ℂ := if a = b then 1 else 0
  let V : ℝ := if a = b then 1 / (2 * ε - 1) else 2 * ε / ((2 * ε) ^ 2 - 1)
  have r : ∀ c : ℝ, 1 / 2 < ((ε : ℂ) - c * Complex.I).re := fun c => by simpa using e
  have base : ∀ c : ℝ, ⟪into empty, lone a b (ε - c * Complex.I)⟫_ℂ = k := fun c => by rw [lone_eq a b (r c), into.inner_map_map, vacuum_single]
  have len : ∀ c : ℝ, ‖lone a b (ε - c * Complex.I) - k • into empty‖ ^ 2 = V := fun c => by
    have s := spread a b e c
    rw [base] at s
    rw [show V = _ from s.symm, @norm_sub_sq ℂ, inner_smul_right, ← inner_conj_symm, base, norm_smul, into.norm_map, empty_length, mul_one]
    simp only [k]
    split_ifs
    · simp
      ring
    · simp
  have V0 : 0 ≤ V := by rw [← len 0]; positivity
  have bound : ‖geometry e r0 τ a b (calm (mid ε)) - k • into empty‖ ≤ √V := dense_length fun v => by
    have i1 : Integrable fun c : ℝ => (rim ρ τ c : ℂ) * ⟪into v.1, lone a b (ε - c * Complex.I)⟫_ℂ := by
      obtain ⟨c1, C, hC⟩ : Continuous (fun c : ℝ => ⟪into v.1, lone a b (ε - c * Complex.I)⟫_ℂ) ∧ ∃ C, ∀ c : ℝ, ‖⟪into v.1, lone a b (ε - c * Complex.I)⟫_ℂ‖ ≤ C :=
        ⟨continuous_const.inner ((lone_continuous a b).comp_continuous (by fun_prop) r), ‖into v.1‖ * (1 + 1 / (2 * (ε - 1 / 2))), fun c => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (lone_bounded a b (by linarith) (by simp)) (norm_nonneg _))⟩
      refine ((rim_integrable r0 τ).norm.mul_const C).mono' ((rim_integrable r0 τ).ofReal.aestronglyMeasurable.mul c1.aestronglyMeasurable) (Eventually.of_forall fun c => ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hC c) (norm_nonneg _)
    have i2 : Integrable fun c : ℝ => (rim ρ τ c : ℂ) * ⟪into v.1, k • into empty⟫_ℂ := (rim_integrable r0 τ).ofReal.mul_const _
    have t : ⟪into v.1, k • into empty⟫_ℂ = ∫ c, (rim ρ τ c : ℂ) * ⟪into v.1, k • into empty⟫_ℂ := by
      rw [integral_mul_const, show ∫ c, (rim ρ τ c : ℂ) = ((∫ c, rim ρ τ c : ℝ) : ℂ) from integral_ofReal, rim_total r0, Complex.ofReal_one, one_mul]
    have s : ⟪among v, geometry e r0 τ a b (calm (mid ε)) - k • into empty⟫_ℂ = ∫ c, (rim ρ τ c : ℂ) * ⟪into v.1, lone a b (ε - c * Complex.I) - k • into empty⟫_ℂ := by
      rw [inner_sub_right, geometry_inner]
      show blend (veil (rim ρ τ) ε) a b v void - ⟪into v.1, k • into empty⟫_ℂ = _
      rw [veil_empty (rim_integrable r0 τ) e, t, ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun c => by simp only [inner_sub_right, mul_sub])
    rw [s]
    refine (norm_integral_le_of_norm_le ((rim_integrable r0 τ).mul_const (√V * ‖v.1‖)) (Eventually.of_forall fun c => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rim_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (rim_nonneg _ _ _)
      rw [into.norm_map, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (len c).le) (norm_nonneg _)
    · rw [integral_mul_const, rim_total r0, one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans (Real.sq_sqrt V0).le

#print axioms empty_one
#print axioms event_total
#print axioms event_flat
#print axioms event_lengths
#print axioms event_moves
#print axioms event_time
#print axioms dense_length
#print axioms event_spread
end Outwards
