import ModularTime.AreaOccupation

/-! Clipped spectral error on arbitrary joint preparations. In this
normalization aᵢ includes a fixed upper bound on the local ladder
coefficients. P is the part below the weighted number cutoff J.
The forms of the projection and the spectral clip enter as hypotheses. -/
noncomputable section
namespace ModularTime.Gowdy.Meter
open Finset Real Pair
set_option maxHeartbeats 900000

def capped (J x : ℝ) := min J |x|
def defect (e : ℝ) := √(min 1 e)
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {J : ℝ}

theorem defect_sq {e : ℝ} (he : 0 ≤ e) : defect e ^ 2 ≤ 1 := by
  unfold defect
  rw [Real.sq_sqrt (le_min zero_le_one he)]
  exact min_le_left _ _

theorem defect_le (e : ℝ) : defect e ≤ √e := Real.sqrt_le_sqrt (min_le_right _ _)

theorem with_noise (hJ : 0 ≤ J) (x y : ℝ) :
    capped J (x+y)^2 ≤ 2*capped J x^2 + 2*y^2 := by
  have h : capped J (x+y) ≤ capped J x + |y| := by
    unfold capped
    rcases le_total J |x| with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (abs_add_le _ _)
  refine (pow_le_pow_left₀ (le_min hJ (abs_nonneg _)) h 2).trans ?_
  linarith only [sq_nonneg (capped J x - |y|),sq_abs y]

theorem estimate {e J L C x : ℝ} (hJ : 0 < J)
    (h₁ : J*|e| ≤ C*|x|) (h₂ : |e| ≤ L) (hL : L ≤ C) :
    e^2 ≤ C^2*capped J x^2/J^2 := by
  have h : J*|e| ≤ C*capped J x := by
    rcases le_total J |x| with h | h
    · rw [capped,min_eq_left h,mul_comm C]
      exact mul_le_mul_of_nonneg_left (h₂.trans hL) hJ.le
    · rwa [capped,min_eq_right h]
  have hi := pow_le_pow_left₀ (mul_nonneg hJ.le (abs_nonneg _)) h 2
  rw [mul_pow,sq_abs,mul_pow,mul_comm (J^2)] at hi
  exact (le_div_iff₀ (sq_pos_of_pos hJ)).mpr hi

/-- No independence or second generator moment. The three bounds on
the unmeasured variables are the number cutoff, the excited matrix
bound from occupation, and the contractive spectral clip. -/
theorem clipped (M : Blocks ι H) (P T : H) (a e : ι → ℝ) {y tailNorm : ℝ}
    (hJ : 0 < J) (ha : ∀ i, 0 ≤ a i) (hp : ‖P‖ ≤ 1)
    (hQ : ∀ i, ‖M.Q i P‖ ≤ defect (e i))
    (ht : J*tailNorm^2 ≤ (∑ i, a i*e i)/2)
    (hT : ‖T‖^2 ≤ 3*J*((∑ i, a i*e i)/2))
    (hy : |y| ≤ ‖(∑ i, a i • M.B i P)+T‖ + J*tailNorm) :
    y^2 ≤ 8*(∑ i, a i^2) + 16*(∑ i, a i*defect (e i))^2 +
      7*J*(∑ i, a i*e i) := by
  let L := ∑ i, a i • M.B i P
  have hL : ‖L‖^2 ≤ 2*(∑ i, a i^2) + 4*(∑ i, a i*defect (e i))^2 := by
    apply le_trans (M.fluctuation_le univ a P (fun i _ => ha i) hp)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (ha i) (norm_nonneg _))
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hQ i) (ha i)) _
  have h : |y| ≤ ‖L‖ + ‖T‖ + J*tailNorm :=
    hy.trans (add_le_add_right (norm_add_le _ _) _)
  have hi := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hi
  linarith only [hi,sq_nonneg (‖L‖+‖T‖-J*tailNorm),sq_nonneg (‖L‖-‖T‖),
    hL,hT,mul_le_mul_of_nonneg_left ht hJ.le]

end ModularTime.Gowdy.Meter
