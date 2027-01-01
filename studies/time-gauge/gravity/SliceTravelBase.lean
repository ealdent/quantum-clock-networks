import SliceDrift

/-! # A calibrated pointer witnesses Heisenberg motion on any subinterval -/
noncomputable section
namespace ADM.Slice
open Set
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Y : E →L[ℂ] E} {h C r t L : ℝ} {x : E}

/-- Exact conversion of a Schrödinger reading error into a Heisenberg error. -/
theorem view_error (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (z : ℂ) (x : E) (t : ℝ) :
    ‖view A h Y t x - z • x‖ =
      ‖Y (A.U h⁻¹ 0 t x) - z • A.U h⁻¹ 0 t x‖ := by
  rw [← A.U_norm h⁻¹ t 0 (Y (A.U h⁻¹ 0 t x) - z • A.U h⁻¹ 0 t x),
    map_sub,map_smul,A.U_inverse]
  rfl

/-- A single normalized input suffices for an operator-norm lower bound.
The two readings and their errors need not be independent. -/
theorem view_gap (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (hx : ‖x‖ = 1)
    (r t p q : ℝ) :
    |q-p| ≤ ‖view A h Y t - view A h Y r‖ +
      ‖Y (A.U h⁻¹ 0 t x) - (q:ℂ) • A.U h⁻¹ 0 t x‖ +
      ‖Y (A.U h⁻¹ 0 r x) - (p:ℂ) • A.U h⁻¹ 0 r x‖ := by
  have hn : ‖(q:ℂ) • x - (p:ℂ) • x‖ = |q-p| := by
    rw [← sub_smul,norm_smul,hx,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
  have he := (view A h Y t - view A h Y r).le_opNorm x
  rw [ContinuousLinearMap.sub_apply,hx,mul_one] at he
  rw [← hn,← view_error,← view_error]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (view A h Y r x) _).trans
    (add_le_add ?_ le_rfl)
  rw [add_comm,norm_sub_rev (view A h Y t x)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (view A h Y t x) _).trans
    (add_le_add le_rfl he)

/-- If the average speed on a nondegenerate segment is at least L, then
some time in that very segment has an order-h commutator. -/
theorem travel_witness (A : Path E) (hh : 0 < h) (hY : IsSelfAdjoint Y)
    (hC : 0 < C) (hc : ∀ z, ‖A.H z‖ ≤ C) (hL : 0 ≤ L) (ht : 0 < |t-r|)
    (hm : L * |t-r| ≤ ‖view A h Y t - view A h Y r‖) :
    ∃ v ∈ uIcc r t, L^2 / (2*C) * h ≤
      ‖view A h Y v * velocity A h Y v - velocity A h Y v * view A h Y v‖ := by
  obtain ⟨v,hv,hmax⟩ := (isCompact_uIcc (a := r) (b := t)).exists_isMaxOn
    ⟨r,left_mem_uIcc⟩ (velocity_continuous A h Y).norm.continuousOn
  have hn := (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := view A h Y) (f' := velocity A h Y) (C := ‖velocity A h Y v‖)
    (fun z _ => (view_deriv A h Y z).hasDerivWithinAt)
    (fun z hz => hmax hz) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs] at hn
  have hs := (mul_le_mul_iff_left₀ ht).mp (hm.trans hn)
  refine ⟨v,hv,?_⟩
  rw [div_mul_eq_mul_div,mul_comm (L^2),div_le_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hs 2) hh.le).trans
    ((velocity_bound A hh hY v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc v) (by norm_num)) (norm_nonneg _)))

#print axioms view_error
#print axioms view_gap
#print axioms travel_witness

end ADM.Slice
