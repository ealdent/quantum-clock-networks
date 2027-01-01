import GowdySingleOverlap

/-! # A linear bound for accumulated disturbance with no commutation premise

For a symmetric contraction C, the quadratic form of 1−C decreases
under C. This gives 1−Cⁿ ≤ n(1−C) without a spectral representation.
Applied to the overlap it controls the whole finite quantum instrument.
-/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

section
variable (C : E →L[ℂ] E) (hs : ∀ x y, ⟪C x,y⟫_ℝ = ⟪x,C y⟫_ℝ)
  (hc : ∀ x, ‖C x‖ ≤ ‖x‖)

private theorem inner_bound (hc : ∀ x, ‖C x‖ ≤ ‖x‖) (x : E) :
    |⟪C x,x⟫_ℝ| ≤ ‖x‖^2 :=
  (abs_real_inner_le_norm _ _).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg x))

include hs hc in
private theorem form_step (x : E) :
    ‖C x‖^2 - ⟪C (C x),C x⟫_ℝ ≤ ‖x‖^2 - ⟪C x,x⟫_ℝ := by
  have h := (abs_le.mp (inner_bound C hc (x-C x))).1
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs (C x) x,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (C x) x] at h
  linarith only [h]

include hs hc in
private theorem form_power (x : E) (n : ℕ) :
    ‖(C^n) x‖^2 - ⟪C ((C^n) x),(C^n) x⟫_ℝ ≤ ‖x‖^2 - ⟪C x,x⟫_ℝ := by
  induction n with
  | zero => rw [pow_zero,ContinuousLinearMap.one_apply]
  | succ n ih =>
    rw [pow_succ' C n,ContinuousLinearMap.mul_apply]
    exact (form_step C hs hc _).trans ih

include hs hc in
private theorem mixed (x y : E) :
    2 * (⟪y,x⟫_ℝ - ⟪C y,x⟫_ℝ) ≤
      (‖x‖^2 - ⟪C x,x⟫_ℝ) + (‖y‖^2 - ⟪C y,y⟫_ℝ) := by
  have h := (abs_le.mp (inner_bound C hc (y-x))).2
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs x y,
    real_inner_comm (C y) x,norm_sub_sq_real] at h
  linarith only [h]

include hs hc in
theorem linear_power (x : E) (n : ℕ) :
    ‖x‖^2 - ⟪(C^n) x,x⟫_ℝ ≤ n * (‖x‖^2 - ⟪C x,x⟫_ℝ) := by
  induction n with
  | zero =>
    rw [pow_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq]
    simp
  | succ n ih =>
    rw [pow_succ' C n,ContinuousLinearMap.mul_apply,Nat.cast_succ]
    linarith only [ih,mixed C hs hc x ((C^n) x),form_power C hs hc x n]
end

theorem shots_error {B : Instrument A E} (hB : B.Symmetric) (p : Model A)
    (x : E) (n : ℕ) :
    err (shots B n) (iid p n) x ≤ n * err B p x := by
  rw [err_eq,err_eq,overlap_power]
  linarith only [linear_power _ (overlap_symm hB p) (overlap_contraction B p) x n]

theorem mass_comparison (B : Instrument A E) (p : Model A) {x : E} (hx : ‖x‖ = 1)
    (F : Finset A) : B.mass x F ≤ 2 * (∑ i ∈ F, p.chance i) + 2 * err B p x := by
  have hi (i : A) :
      B.born x i ≤ 2 * p.chance i + 2 * ‖B.branch i x - p.amp i • x‖^2 := by
    have h := norm_le_norm_sub_add (B.branch i x) (p.amp i • x)
    have he := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_smul,Real.norm_eq_abs,hx,mul_one] at he
    unfold Instrument.born Model.chance
    nlinarith only [he,sq_nonneg (‖B.branch i x - p.amp i • x‖ - |p.amp i|),sq_abs (p.amp i)]
  have h := Finset.sum_le_sum (s:=F) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by norm_num)))

theorem shots_bound {B : Instrument A E} (hB : B.Symmetric) (p : Model A)
    {x : E} (hx : ‖x‖ = 1) (n : ℕ) (F : Finset (Tape A n)) :
    (shots B n).mass x F ≤ 2 * (∑ i ∈ F, (iid p n).chance i) + 2 * n * err B p x := by
  refine (mass_comparison _ _ hx _).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (shots_error hB p x n) (by norm_num)

#print axioms shots_error
#print axioms shots_bound

end ADM.Gowdy.Single
