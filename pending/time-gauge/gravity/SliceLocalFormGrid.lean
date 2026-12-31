import SliceSiteGridBase
import SliceReductionSkew

/-! Finite averages for a single translated output vector. -/
noncomputable section
namespace ADM.Slice.LocalForm
open Filter Set ContinuousLinearMap LocalAction.Torus
open Reduction (Fixed skewBall skew_closed skew_convex)
open scoped Topology InnerProduct InnerProductSpace Real
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1100000

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
    {w : X → F} {b : F} {y : X} {d ε : ℝ}

/-- Translate the entire grid, keeping the vector b fixed. -/
def mean (w : X → F) (n : ℕ) (z : X) : F :=
  (1 / (n:ℝ)^3 : ℝ) • ∑ p : Fin 3 → Fin n, w (z + grid n p)

theorem mean_covariant (hw : ∀ d x, T d (w x) = w (d+x)) (n : ℕ) (d z : X) :
    T d (mean w n z) = mean w n (d+z) := by
  rw [mean,mean,← Complex.coe_smul,map_smul,Complex.coe_smul,map_sum]
  simp only [hw,add_assoc]

theorem output_norm (hw : ∀ d x, T d (w x) = w (d+x)) (z : X) : ‖w z‖ = ‖w 0‖ := by
  simpa only [hw,add_zero] using (T z).norm_map (w 0)

/-- One potentially overlapping cell costs at most twice the product
of the vector norms. No field product or regularity is used. -/
theorem mean_bound (hw : ∀ d x, T d (w x) = w (d+x))
    {n : ℕ} (hn : 0 < n) (hd : d < 1/(2*π*(n:ℝ))) (hε : 0 ≤ ε)
    (hout : ∀ x, d < chord x y → ‖⟪w x,b⟫_ℂ - ⟪b,w x⟫_ℂ‖ ≤ ε) (z : X) :
    ‖⟪mean w n z,b⟫_ℂ - ⟪b,mean w n z⟫_ℂ‖ ≤ ε + 2*‖w 0‖*‖b‖/(n:ℝ)^3 := by
  classical
  obtain ⟨i,hi⟩ := SiteGrid.exceptional y zero_lt_one hn hd z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (p : Fin 3 → Fin n) :=
    ⟪w (z + grid n p),b⟫_ℂ - ⟪b,w (z + grid n p)⟫_ℂ
  have hs (p : Fin 3 → Fin n) : ‖f p‖ ≤ ε + if p = i then 2*‖w 0‖*‖b‖ else 0 := by
    by_cases hp : p = i
    · rw [if_pos hp]
      refine (norm_sub_le _ _).trans
        ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
      rw [output_norm hw,mul_comm ‖b‖]
      linarith only [hε]
    · rw [if_neg hp,add_zero]
      exact hout _ (by simpa only [one_mul] using hi p hp)
  have hsum : ‖∑ p, f p‖ ≤ (n:ℝ)^3*ε + 2*‖w 0‖*‖b‖ := by
    refine (norm_sum_le _ f).trans ((Finset.sum_le_sum (fun p _ => hs p)).trans_eq ?_)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,grid_card,
      nsmul_eq_mul,Nat.cast_pow,Fintype.sum_ite_eq' i (fun _ => 2*‖w 0‖*‖b‖)]
  rw [mean,inner_smul_left_eq_smul,inner_smul_right_eq_smul,← smul_sub,sum_inner,inner_sum,
    ← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1/(n:ℝ)^3)).trans_eq ?_
  field_simp

variable [CompleteSpace E] [CompleteSpace F]

theorem mean_project (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    {n : ℕ} (hn : 0 < n) (z : X) :
    (J.toContinuousLinearMap†) (mean w n z) = (J.toContinuousLinearMap†) (w 0) := by
  have h (x : X) : (J.toContinuousLinearMap†) (w x) = (J.toContinuousLinearMap†) (w 0) := by
    simpa only [hw,add_zero] using q.adjoint_shift x (w 0)
  rw [mean,map_smul_of_tower,map_sum]
  simp only [h,Finset.sum_const,Finset.card_univ,grid_card,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow,smul_smul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [one_div,inv_mul_cancel₀ (pow_ne_zero _ hn'),one_smul]

#print axioms mean_covariant
#print axioms mean_bound
#print axioms mean_project
end ADM.Slice.LocalForm
