import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open Real
namespace UnknownMemory

/-- A projected state can have arbitrary old correlations in its two
    blocks. Its two action-diagonal blocks have to agree. -/
theorem equalBlocks {A : Type*} (rho : Bool → Bool → A)
    (h : ∀ i j, rho (!i) (!j) = rho i j) : rho true true = rho false false :=
  h false false

def response (x y z w : ℝ) :=
  z*((cos x+cos y)/2) + w*((sin x+sin y)/2)

theorem length (x y : ℝ) :
    ((cos x+cos y)/2)^2 + ((sin x+sin y)/2)^2 = cos ((x-y)/2)^2 := by
  have h : cos (x-y) = 2*cos ((x-y)/2)^2 - 1 := by
    convert cos_two_mul ((x-y)/2) using 2
    ring
  rw [cos_sub] at h
  linear_combination (sin_sq_add_cos_sq x)/4 + (sin_sq_add_cos_sq y)/4 + h/2

theorem disk (x y z w : ℝ) (state : z^2+w^2 ≤ 1) :
    |response x y z w| ≤ |cos ((x-y)/2)| := by
  apply sq_le_sq.mp
  rw [← length]
  have h := mul_le_mul_of_nonneg_right state
    (add_nonneg (sq_nonneg ((cos x+cos y)/2)) (sq_nonneg ((sin x+sin y)/2)))
  unfold response
  nlinarith only [h, sq_nonneg (z*((sin x+sin y)/2) - w*((cos x+cos y)/2))]

theorem nullBound (x y z w : ℝ) (state : z^2+w^2 ≤ 1) :
    |response x y z w| ≤ |(x-(y-π))/2| := by
  have h : cos ((x-y)/2) = sin ((x-(y-π))/2) := by
    rw [show (x-(y-π))/2=(x-y)/2+π/2 by ring, sin_add_pi_div_two]
  have d := disk x y z w state
  rw [h] at d
  exact d.trans abs_sin_le_abs

theorem opposite (z w : ℝ) : response 0 π z w = 0 := by
  simp [response]

/-- Equal-prior scores against *any* projected state on this code.
    x,y are enclosed independently in check.py. -/
theorem againstAll (x y z w : ℝ) (state : z^2+w^2 ≤ 1)
    (hx : |x| ≤ 0.0344) (hy : |y-π| ≤ 0.0013) :
    let gap := (3/10)*(cos x - cos y) - response x y z w
    0.6454 < 1/2+gap/4 ∧ 0.5925 < 1/2+(2/π)*gap/4 := by
  have hn := nullBound x y z w state
  have he := abs_le.mp hx
  have hf := abs_le.mp hy
  have hb : |(x-(y-π))/2| ≤ 0.01785 := by rw [abs_le]; constructor <;> linarith
  have hr := (le_abs_self _).trans (hn.trans hb)
  have a := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have b := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have j := Real.one_sub_sq_div_two_le_cos (x:=y-π)
  rw [cos_sub_pi] at j
  have g : 0.5819 < (3/10)*(cos x - cos y) - response x y z w := by
    linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  have p : 0.636 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d20]
  dsimp
  exact ⟨by linarith, by linarith only [mul_le_mul p g.le (by norm_num) (by positivity)]⟩

/-- An absolute geometric multiplier that maps a nonzero transported
    solution to another solution must agree on each pair of sections.
    A single nonzero momentum component suffices. -/
theorem absolute {K : Type*} [Field K] (x y U m n : K)
    (hy : y ≠ 0) (relation : y=U*x) (preserved : n*y=U*(m*x)) : n=m := by
  apply mul_right_cancel₀ hy
  rw [preserved,relation]
  ring

#print axioms equalBlocks
#print axioms length
#print axioms disk
#print axioms nullBound
#print axioms opposite
#print axioms againstAll
#print axioms absolute
end UnknownMemory
