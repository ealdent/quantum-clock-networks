import SplitSliceBase

/-! # A Bessel bound from the absolute Gram row sums -/
noncomputable section
namespace ADM.Split.Clock
open scoped InnerProductSpace
open Finset
set_option maxHeartbeats 700000

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {ι : Type} [Fintype ι]

private theorem symmetric_sum (w : ι → ι → ℝ) (h : ∀ i j, 0 ≤ w i j)
    (hw : ∀ i j, w i j = w j i) (a : ι → ℝ) (C : ℝ)
    (hr : ∀ i, ∑ j, w i j ≤ C) :
    (∑ i, ∑ j, a i * a j * w i j) ≤ C * ∑ i, a i ^ 2 := by
  have h₁ : (∑ i, ∑ j, a i ^ 2 * w i j) ≤ C * ∑ i, a i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [←mul_sum,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have h₂ : (∑ i, ∑ j, a j ^ 2 * w i j) ≤ C * ∑ i, a i ^ 2 := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
      congrArg (fun r => a j ^ 2 * r) (hw i j))) h₁
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul (C * _)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a i - a j)]) (h i j)

/-- Synthesis estimate for a finite family. No orthogonality assumption. -/
theorem gram_synthesis (v : ι → H) (C : ℝ)
    (hr : ∀ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖ ≤ C) (a : ι → ℂ) :
    ‖∑ i, a i • v i‖^2 ≤ C * ∑ i, ‖a i‖^2 := by
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ)]
  refine le_trans (Complex.re_le_norm _) ?_
  rw [sum_inner]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (symmetric_sum (fun i j => ‖⟪v i,v j⟫_ℂ‖) (fun _ _ => norm_nonneg _)
    (fun i j => norm_inner_symm _ _) (fun i => ‖a i‖) C hr)
  refine sum_le_sum fun i _ => ?_
  rw [inner_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => ?_)
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj,mul_assoc]

/-- Any common bound on the absolute Gram row sums bounds the sum of
squared overlaps with a fixed vector, times its squared norm. -/
theorem gram_bessel (v : ι → H) (C : ℝ) (hc : 0 ≤ C)
    (hr : ∀ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖ ≤ C) (x : H) :
    (∑ i, ‖⟪x,v i⟫_ℂ‖^2) ≤ C * ‖x‖^2 := by
  let a (i : ι) := ⟪v i,x⟫_ℂ
  let y := ∑ i, a i • v i
  let B := ∑ i, ‖a i‖^2
  have he : ⟪x,y⟫_ℂ = (B : ℂ) := by
    unfold y B
    rw [inner_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_right,←inner_conj_symm]
    exact (Complex.mul_conj (a i)).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hn : B ≤ ‖x‖ * ‖y‖ := by
    have h := norm_inner_le_norm (𝕜:=ℂ) x y
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb] at h
    exact h
  simp_rw [norm_inner_symm (𝕜:=ℂ) x]
  change B ≤ C * ‖x‖^2
  rcases hb.eq_or_lt with h | h
  · rw [←h]; exact mul_nonneg hc (sq_nonneg _)
  apply le_of_mul_le_mul_left _ h
  calc
    B * B ≤ (‖x‖ * ‖y‖)^2 := by rw [←sq]; exact pow_le_pow_left₀ hb hn _
    _ = ‖x‖^2 * ‖y‖^2 := mul_pow _ _ _
    _ ≤ ‖x‖^2 * (C * B) := mul_le_mul_of_nonneg_left (gram_synthesis v C hr a) (sq_nonneg _)
    _ = _ := by ring

#print axioms gram_synthesis
#print axioms gram_bessel
end ADM.Split.Clock
