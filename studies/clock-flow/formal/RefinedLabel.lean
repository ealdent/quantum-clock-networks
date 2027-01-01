import ClockFlow.Compatible
import ClockFlow.BinaryMixture

/-! A block-resolving test of the finite realization. A nonzero
directional contrast with silent mean return forces a detectable
response after conditioning on the classical label. -/
noncomputable section
namespace ClockFlow.Spin
open Real Arrow FiniteSignal Gallery Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {N j k : ℕ}

theorem sum_directions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Polar E) (x : E) :
    tick P.U (-1) x + tick P.U 1 x = -((2:ℝ) • x) - (4:ℝ) • P.R (P.R x) := by
  rw [P.opposite,P.clock_step,P.operator]
  change _ + -((P.C-P.R) ((P.C-P.R) x)) = _
  simp only [LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add,P.defect]
  module

theorem unmasked (t : ι → ℝ) (x y : Space ι) :
    (polar t).probe x y (-1) + (polar t).probe x y 1 =
      ∑ i, (4*sin (right (t i))^2-2) * inner ℝ (y i) ((polar t).R x i) := by
  rw [Polar.probe,Polar.probe,← inner_add_right,← map_add,sum_directions,PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [← real_inner_smul_right]
  congr 1
  let s := (sin (right (t i)):ℂ)
  let r := -s * Complex.I
  change r * (-((2:ℝ) • x i) - (4:ℝ) • (r * (r * x i))) =
    (4*sin (right (t i))^2-2:ℝ) • (r * x i)
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  unfold r s
  linear_combination 4 * (sin (right (t i)):ℂ)^3 * Complex.I * x i * Complex.I_sq

def resolved (t : ι → ℝ) (x y : Space ι) :=
  ∑ i, |inner ℝ (y i) ((polar t).R x i)|

theorem witness (t : ι → ℝ) (x y : Space ι) :
    |(polar t).probe x y (-1) + (polar t).probe x y 1| ≤ 2 * resolved t x y := by
  rw [unmasked,resolved,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (sin (right (t i)))],
    by nlinarith [sin_sq_le_one (right (t i))]⟩

theorem detailed (x y : Space (Fin (N+1))) :
    resolved (turns N) x y =
      ∑ i, rad N i ^ 2 * |(pair (bias N i) (localRead y i) (localRead x i)).im| := by
  apply sum_congr rfl
  intro i _
  rw [(covariance _ _ _).2]
  have d (v : Space (Fin (N+1))) : v i = rad N i • localRead v i := by
    rw [Complex.real_smul,localRead,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (label_pos N i).ne')]
  change |inner ℝ (y i) (-(bias N i:ℂ) * Complex.I * x i)| = _
  rw [d x,d y,mul_smul_comm,real_inner_smul_right,real_inner_smul_left,
    ← mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg _)]

end ClockFlow.Spin
