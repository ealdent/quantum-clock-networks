import ClockFlow.LatchSource

/-! A uniform Gram lower bound constructs unambiguous success vectors
on the algebraic span of the orbit by contraction. -/
noncomputable section
namespace ClockFlow.Source
open Finset
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {q : ℝ} {s : ℤ → A} {v : ℤ → B}

def Gram (s : ℤ → A) (q : ℝ) := ∀ (D : Finset ℤ) (z : ℤ → ℂ),
  q*(∑ i ∈ D, ‖z i‖^2) ≤ ‖∑ i ∈ D, z i • s i‖^2

theorem lower (h : Gram s q) (sep : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (w : ∀ i, ‖v i‖^2 = q) (D : Finset ℤ) (z : ℤ → ℂ) :
    ‖∑ i ∈ D, z i • v i‖ ≤ ‖∑ i ∈ D, z i • s i‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  apply le_trans _ (h D z)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),mul_sum]
  simp only [inner_sum,sum_inner,map_sum]
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [inner_self_eq_norm_sq,norm_smul,mul_pow,w,mul_comm]
  · intro j _ hj
    rw [inner_smul_left,inner_smul_right,sep j i hj]
    simp

theorem constant {M : B → B} {K : A →ₗ[ℂ] B}
    (h : Writer K s M q) (i j : ℤ) (a : ℂ) (d : i ≠ j) :
    q+‖a‖^2*q ≤ ‖s i - a • s j‖^2 := by
  have y := pow_le_pow_left₀ (norm_nonneg _) (h.shrink (s i - a • s j)) 2
  rw [map_sub,map_smul,norm_sub_sq (𝕜 := ℂ),inner_smul_right,unambiguous h,if_neg d,
    mul_zero,norm_smul,mul_pow,h.chance,h.chance] at y
  simpa using y

end ClockFlow.Source
