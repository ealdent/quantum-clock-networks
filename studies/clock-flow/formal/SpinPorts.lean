import ClockFlow.ReturnError
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independent two-level blocks supply the real fluctuation space.
The phase is chosen in the closed right half-plane. -/
noncomputable section
namespace ClockFlow.Spin
open Real Arrow FiniteSignal
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]
abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι

def cis (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

theorem unit (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cosine (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _
theorem sine (x : ℝ) : (cis x).im = sin x := Complex.exp_ofReal_mul_I_im _
theorem add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem dot (a x y : ℝ) :
    inner ℝ ((a:ℂ)*cis x) ((a:ℂ)*cis y) = a^2*cos (x-y) := by
  change (((a:ℂ)*cis y) * conj ((a:ℂ)*cis x)).re = _
  simp [Complex.mul_re,Complex.mul_im,cosine,sine,cos_sub]
  ring

def right (x : ℝ) := if 0 ≤ cos x then x else x-π

theorem pos (x : ℝ) : 0 ≤ cos (right x) := by
  rw [right]
  split_ifs with e
  · exact e
  rw [cos_sub_pi]
  linarith

theorem twice (x : ℝ) : cis (right x) * cis (right x) = cis (2*x) := by
  rw [← add,right]
  split_ifs
  · rw [two_mul]
  rw [show x-π+(x-π)=2*x-2*π by ring]
  apply Complex.ext
  · rw [cosine,cosine,cos_sub_two_pi]
  rw [sine,sine,sin_sub_two_pi]

def blocks (f : ι → ℂ) : Space ι →ₗ[ℝ] Space ι where
  toFun x := WithLp.toLp 2 fun i => f i * x i
  map_add' x y := PiLp.ext fun i => by
    change f i * (x i+y i) = f i * x i+f i * y i
    rw [mul_add]
  map_smul' r x := PiLp.ext fun i => by
    change f i * (r • x i) = r • (f i * x i)
    rw [Complex.real_smul,Complex.real_smul,mul_left_comm]

def polar (t : ι → ℝ) : Polar (Space ι) where
  C := blocks fun i => (cos (right (t i)):ℂ)
  R := blocks fun i => -(sin (right (t i)):ℂ)*Complex.I
  skew x y := by
    rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (y i * conj (-(sin (right (t i)):ℂ)*Complex.I*x i)).re =
      -((-(sin (right (t i)):ℂ)*Complex.I*y i)*conj (x i)).re
    simp [Complex.mul_re,Complex.mul_im]
    ring
  symm x y := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (y i * conj ((cos (right (t i)):ℂ)*x i)).re =
      (((cos (right (t i)):ℂ)*y i)*conj (x i)).re
    simp [Complex.mul_re,Complex.mul_im]
    ring
  positive x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ (((cos (right (t i)):ℂ)*x i) * conj (x i)).re
    simp [Complex.mul_re,Complex.mul_im]
    rw [← Complex.ofReal_cos,Complex.ofReal_re]
    nlinarith [mul_nonneg (pos (t i)) (sq_nonneg (x i).re),
      mul_nonneg (pos (t i)) (sq_nonneg (x i).im)]
  defect x := by
    apply PiLp.ext
    intro i
    let u := right (t i)
    change (cos u:ℂ)*((cos u:ℂ)*x i) =
      x i + (-(sin u:ℂ)*Complex.I)*((-(sin u:ℂ)*Complex.I)*x i)
    have e : (sin u:ℂ)^2+(cos u:ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq u
    linear_combination x i * e - ((sin u:ℂ)^2*x i)*Complex.I_sq
  commute x := by
    apply PiLp.ext
    intro i
    exact mul_left_comm _ _ _

end ClockFlow.Spin
