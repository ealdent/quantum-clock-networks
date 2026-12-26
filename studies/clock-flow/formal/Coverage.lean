import ClockFlow.FiniteRecovery

/-! A lower bound on source overlap suffices for uniform control.
An input-independent source has the elementary conditioning factor. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

namespace Source
variable {b a : ℝ}

omit [CompleteSpace Y] in
theorem coverage_of_bound (f : C.complete) (h : 0 ≤ b)
    (r : ∀ z, inner ℝ (C.g z) (H.P z) ≤ (1+b^2)*‖C.g z‖^2) : C.coverage b := by
  intro y
  obtain ⟨z,u⟩ := f y
  refine ⟨z,u,?_⟩
  have p := r z
  have k := C.covariance z z
  rw [real_inner_self_eq_norm_sq,v,inner_sub_right,real_inner_self_eq_norm_sq] at k
  have d : ‖H.P y‖^2 ≤ ‖y‖^2 := by
    have w : inner ℝ (H.P y) (H.P y) = inner ℝ y (H.P (H.P y)) := H.orth _ _
    rw [H.proj,real_inner_self_eq_norm_sq] at w
    nlinarith [norm_sub_sq_real y (H.P y),sq_nonneg ‖y-H.P y‖]
  have e : ‖C.e z‖^2 ≤ b^2*‖C.g z‖^2 := by linarith
  rw [u] at e
  nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg b),mul_nonneg h (norm_nonneg y)]

omit [CompleteSpace Y] in
theorem scalar_coverage (p : 0 < a) (r : a ≤ 1)
    (s : ∀ z, C.g z = a • H.P z) : C.coverage (Real.sqrt ((1-a)/a)) := by
  apply coverage_of_bound _ (Real.sqrt_nonneg _)
  · intro z
    rw [s,real_inner_smul_left,real_inner_self_eq_norm_sq,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr r) p.le),
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact le_of_eq (by field_simp; ring)
  intro y
  exact ⟨a⁻¹ • y,by rw [s,map_smul,smul_inv_smul₀ p.ne']⟩

omit [CompleteSpace Y] in
theorem prefix_error {x : Y} (e : C.g x = a • H.P x)
    {k : ℕ} {U : End ℝ Y} (d : C.Cut k U) :
    law a q k • U (H.P x) - op H.T.toLinearMap k (C.A (H.P x)) = U (C.residual x k) := by
  have h : Distance.wave k (pole q) • C.g x + q^k • C.v x =
      law a q k • H.P x := by
    rw [v,e,law]
    module
  rw [← map_smul,← h,← d.near (H.P x),← map_sub,← C.sum,map_add,
    eigen _ (show H.T.toLinearMap (C.g x) = _ from H.zero _),add_sub_add_left_eq_sub,residual]

end Source
end ClockFlow.Persistent
