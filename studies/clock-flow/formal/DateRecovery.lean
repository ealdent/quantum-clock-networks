import ClockFlow.SourceTest

/-! A small total off-diagonal overlap gives a lower Gram bound,
hence unambiguous date vectors by the contraction criterion. -/
noncomputable section
namespace ClockFlow.DateGuess
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ℤ → H} {R : ℝ} {D : Finset ℤ}

def costAt (v : ℤ → H) (i j : ℤ) : ℝ :=
  if i = j then 0 else ‖inner ℂ (v i) (v j)‖

theorem exchange (v : ℤ → H) (i j : ℤ) : costAt v i j = costAt v j i := by
  by_cases h : i=j
  · subst j; rfl
  simp only [costAt,if_neg h,if_neg (Ne.symm h)]
  exact norm_inner_symm _ _

theorem one_pair (unit : ∀ i, ‖v i‖ = 1) (i j : ℤ) (a b : ℂ) :
    (if i=j then ‖a‖^2 else 0) - costAt v i j * (‖a‖^2+‖b‖^2)/2 ≤
      (inner ℂ (a • v i) ((if i=j then a else b) • v j)).re := by
  by_cases h : i=j
  · subst j
    simp [costAt,inner_self_eq_norm_sq_to_K,norm_smul,unit i,← Complex.ofReal_pow]
  simp only [costAt, if_neg h]
  have e := Complex.abs_re_le_norm (inner ℂ (a • v i) (b • v j))
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj] at e
  rw [inner_smul_left,inner_smul_right]
  nlinarith only [(neg_le_abs _).trans e,
    mul_nonneg (norm_nonneg (inner ℂ (v i) (v j))) (sq_nonneg (‖a‖-‖b‖))]

theorem half_cost (z : ℤ → ℂ) (rows : ∀ i ∈ D, ∑ j ∈ D, costAt v i j ≤ R) :
    ∑ i ∈ D, ∑ j ∈ D, costAt v i j * ‖z i‖^2 ≤ R * ∑ i ∈ D, ‖z i‖^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (rows i hi) (sq_nonneg _)

theorem recovery (unit : ∀ i, ‖v i‖ = 1)
    (rows : ∀ D : Finset ℤ, ∀ i ∈ D, ∑ j ∈ D, costAt v i j ≤ R) :
    ClockFlow.Source.Gram v (1-R) := by
  intro s z
  have pair (i : ℤ) (_ : i ∈ s) (j : ℤ) (_ : j ∈ s) :
      (if i=j then ‖z i‖^2 else 0) -
        (costAt v i j*‖z i‖^2 + costAt v j i*‖z j‖^2)/2 ≤
        (inner ℂ (z i • v i) (z j • v j)).re := by
    rw [exchange v j i, ← mul_add]
    have q := one_pair unit i j (z i) (z j)
    rw [show (if i=j then z i else z j) = z j from by split <;> simp_all] at q
    exact q
  have b := sum_le_sum (fun i hi => sum_le_sum (pair i hi))
  have a : ∑ i ∈ s, ∑ j ∈ s, (if i=j then ‖z i‖^2 else 0) = ∑ i ∈ s, ‖z i‖^2 :=
    sum_congr rfl fun i hi => by simp [hi]
  have flip : ∑ i ∈ s, ∑ j ∈ s, costAt v j i * ‖z j‖^2 =
      ∑ j ∈ s, ∑ i ∈ s, costAt v j i * ‖z j‖^2 := sum_comm
  simp only [sum_sub_distrib, ← sum_div, sum_add_distrib,a,flip] at b
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_inner,inner_sum,map_sum]
  rw [sum_comm (s := s) (t := s)]
  refine le_trans ?_ b
  linarith only [half_cost z (rows s)]

end ClockFlow.DateGuess
