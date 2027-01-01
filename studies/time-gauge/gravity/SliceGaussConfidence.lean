import SliceGaussBand

/-! # Exact energy budgets at prescribed norm error and failure probability -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {α δ a ε : ℝ}

/-- Prescribe the entire failure probability, allowing any positive lower
frequency. The same normalized template approximates the entire orbit. -/
theorem gauss_confidence (ha : 0 < a) (hε : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ (x : ↥(GroupLaw.domain flow)) (ξ : H), ‖x.val‖ = 1 ∧ ‖ξ‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re = a + Real.log (4/ε)/δ ∧
      ‖energy flow x‖ ≤ a + 2*Real.log (4/ε)/δ ∧
      ∀ t : ℝ, Shift.Supported (Icc a (a + 2*Real.log (4/ε)/δ))
        (fourier (embed (flow t x.val))) ∧
        Shift.Supported (Icc (t-δ) (t+δ)) (Shift.U t ξ) ∧
        ‖embed (flow t x.val) - Shift.U t ξ‖ ≤ Real.sqrt ε ∧
        (∫ r in (Icc (t-δ) (t+δ))ᶜ, ‖embed (flow t x.val) r‖^2) ≤ ε := by
  have h4 : 1 < 4/ε := (one_lt_div hε).mpr (by linarith only [h1])
  have hl : 0 < Real.log (4/ε) := Real.log_pos h4
  have hE := lt_add_of_pos_right a (div_pos hl hδ)
  obtain ⟨x,ξ,hx,hξ,hm,hb,ht⟩ := gauss_energy ha hE hδ
  have hc : 2*(a+Real.log (4/ε)/δ)-a = a + 2*Real.log (4/ε)/δ := by ring
  rw [hc] at ht hb
  have he : 2 * Real.exp (-((a + Real.log (4/ε)/δ - a)*δ)/2) ≤ Real.sqrt ε := by
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hδ.ne']
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hε.le,sq (Real.exp _),← Real.exp_add,add_halves,
      Real.exp_neg,Real.exp_log (zero_lt_one.trans h4),inv_div]
    exact le_of_eq (by ring)
  refine ⟨x,ξ,hx,hξ,hm,hb,fun t => ?_⟩
  obtain ⟨hs,hu,hn⟩ := ht t
  exact ⟨hs,hu,hn.trans he,(leakage measurableSet_Icc hu (hn.trans he)).trans_eq
    (Real.sq_sqrt hε.le)⟩

/-- At fixed norm error the dimensionless mean energy and upper frequency
are logarithmic in the inverse error. -/
theorem gauss_localize (hα : 0 < α) (h1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ x : ↥(GroupLaw.domain flow), ‖x.val‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re = (1 + 2*Real.log (2/α))/δ ∧
      ‖energy flow x‖ ≤ (1 + 4*Real.log (2/α))/δ ∧
      ∀ t : ℝ, Shift.Supported (Icc (1/δ) ((1+4*Real.log (2/α))/δ))
        (fourier (embed (flow t x.val))) ∧
        ∃ ξ : H, ‖ξ‖ = 1 ∧ Shift.Supported (Icc (t-δ) (t+δ)) ξ ∧
          ‖embed (flow t x.val) - ξ‖ ≤ α := by
  have hp : 0 < 2 * Real.log (2/α) :=
    mul_pos (by norm_num) (Real.log_pos ((one_lt_div hα).mpr (by linarith only [h1])))
  have hh := gauss_band (Real.sqrt_pos.mpr hp) hδ
  rw [Real.sq_sqrt hp.le,show 2*(2*Real.log (2/α)) = 4*Real.log (2/α) by ring] at hh
  obtain ⟨x,ξ,hx,hξ,hm,hb,ht⟩ := hh
  have he : 2 * Real.exp (-(2*Real.log (2/α))/2) = α := by
    rw [neg_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_neg,
      Real.exp_log (by positivity),inv_div,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨x,hx,hm,hb,fun t => ?_⟩
  obtain ⟨hs,hu,hn⟩ := ht t
  exact ⟨hs,Shift.U t ξ,((Shift.U t).norm_map ξ).trans hξ,hu,hn.trans_eq he⟩

#print axioms gauss_confidence
#print axioms gauss_localize
end ADM.Slice.Hardy
