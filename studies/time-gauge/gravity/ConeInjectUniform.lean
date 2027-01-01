import ConeInjectRows

/-! # Uniform continuity estimate for the smoothed charge on the data space -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

theorem init_bound (h : ℝ) (f : State v U κ) (x : ℝ) :
    ‖S h (dt f.1) (0,x)‖ ≤
      (‖Complex.I * (κ:ℂ) - 1/2‖ * 500) * size h f.1 (0,x) := by
  rw [S_initial h f.2.2, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (S_size f.2.1.smooth.continuous h (0,x)) (norm_nonneg _)

def firstRate (κ : ℝ) := 1000 * (‖Complex.I * (κ:ℂ) - 1/2‖ * 500)

theorem first_nn (κ : ℝ) : 0 ≤ firstRate κ := by unfold firstRate; positivity

theorem interval_order (hh : 0 < h) : -h⁻¹ ≤ h⁻¹ :=
  neg_le_self (inv_pos.mpr hh).le

theorem Q_initial (hh : 0 < h) (f g : State v U κ) :
    ‖Q h f.1 g.1 0‖ ≤ firstRate κ * (‖position 0 f‖ * ‖position 0 g‖) := by
  apply pair_bound (interval_order hh) (first_nn κ) h 0 0 f g
  intro x hx
  exact row_bound hh hx (S_size f.2.1.smooth.continuous h (0,x))
    (S_size g.2.1.smooth.continuous h (0,x)) (init_bound h f x) (init_bound h g x)

theorem positions_bounded (hv : v ≠ 0) (hu : Regular U) (κ s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ uIcc 0 s, ∀ f : State v U κ, ‖position t f‖ ≤ M * ‖position 0 f‖ := by
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    (constant_continuous κ).sqrt.continuousOn
  refine ⟨|M|, abs_nonneg _, fun t ht f => (position_bound hv hu t f).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans ((hM t ht).trans (le_abs_self _))

theorem integrate_bound {F G : ℝ → ℂ} {s A B E : ℝ}
    (d : ∀ t, HasDerivAt F (G t) t)
    (d₀ : ‖F 0‖ ≤ A * E) (hd : ∀ t ∈ uIcc 0 s, ‖G t‖ ≤ B * E) :
    ‖F s‖ ≤ (A + B*|s|) * E := by
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) hd (convex_uIcc (0:ℝ) s)
    left_mem_uIcc right_mem_uIcc
  rw [sub_zero, Real.norm_eq_abs] at e
  calc
    ‖F s‖ ≤ ‖F s - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
    _ ≤ B*E*|s| + A*E := add_le_add e d₀
    _ = _ := by ring

theorem Q_uniform (hv : v ≠ 0) (hu : Regular U) (hc : Controlled U) (κ s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ f g : State v U κ,
      ‖Q h f.1 g.1 s‖ ≤ C * (‖position 0 f‖ * ‖position 0 g‖) := by
  obtain ⟨M,hM,hm⟩ := positions_bounded hv hu κ s
  obtain ⟨B,hB,hb⟩ := hc s
  have hr : 0 ≤ errorRate v B := by unfold errorRate; positivity
  refine ⟨firstRate κ + errorRate v B * M^2 * |s|, ?_, fun h hh f g => ?_⟩
  · have := first_nn κ
    positivity
  apply integrate_bound (Q_balance v hh.1 f.2.1.smooth g.2.1.smooth) (Q_initial hh.1 f g)
  intro t ht
  apply (pair_bound (interval_order hh.1) hr h t t f g
    (F := fun x => bulk h f.1 g.1 (t,x) - divergence v h f.1 g.1 (t,x))
    (fun x hx => balance_bound f.2.1 g.2.1 hh.1 hx (hb t ht h hh x hx))).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (hm t ht f) (hm t ht g)
    (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))) hr).trans_eq
  ring

#print axioms Q_initial
#print axioms positions_bounded
#print axioms Q_uniform
end ADM.Cone.KG.Observe.Smooth
