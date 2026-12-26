import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A global lower affine support for the exponential response.
Low energies matter: the support need not work with coefficient one. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}

def eps (q : ℝ) := exp (-q)
def slope (q : ℝ) := 1-(q+1)*eps q

theorem eps_pos (q : ℝ) : 0 < eps q := exp_pos _
theorem recover (q : ℝ) : eps q*exp q=1 := by rw [eps,← exp_add,neg_add_cancel,exp_zero]

theorem touch (s q : ℝ) : eps q*(1+q-s) ≤ eps s := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (q-s)) (eps_pos q).le
  rw [eps,← exp_add,show -q+(q-s) = -s by ring] at h
  unfold eps
  linarith

theorem root_touch (s q : ℝ) :
    (√(eps s)-√(eps q))^2 ≤ eps s-eps q*(1+q-s) := by
  have h := touch ((s+q)/2) q
  have j : eps ((s+q)/2) = √(eps s)*√(eps q) := by
    rw [← sqrt_mul (eps_pos s).le]
    symm
    apply (sqrt_eq_iff_mul_self_eq (mul_nonneg (eps_pos _).le (eps_pos _).le) (eps_pos _).le).mpr
    simp only [eps,← exp_add]
    congr 1
    ring
  rw [j] at h
  nlinarith [sq_sqrt (eps_pos s).le,sq_sqrt (eps_pos q).le]

theorem small (a : 0 ≤ s) : eps s ≤ 1 := exp_le_one_iff.mpr (by linarith)

theorem tangent (a : 0 ≤ s) (h : 0 ≤ q) (e : (q+1)*eps q ≤ 1/16) :
    eps q*(1-slope q*eps q) + eps q*(1-2*slope q*eps q)*(q-s) ≤
    eps s - slope q*eps s^2 := by
  have b := eps_pos s
  have w := eps_pos q
  have f : eps q ≤ 1/16 := by nlinarith
  have l : 0 ≤ slope q := by unfold slope; linarith
  have g : slope q ≤ 1 := by unfold slope; nlinarith
  by_cases y : eps s ≤ 1/4
  · have u : √(eps s) ≤ 1/2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have v : √(eps q) ≤ 1/4 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have r : slope q*(√(eps s)+√(eps q))^2 ≤ 1-2*slope q*eps q := by
      apply (mul_le_of_le_one_left (sq_nonneg _) g).trans
      nlinarith [sqrt_nonneg (eps s),sqrt_nonneg (eps q)]
    have m := mul_le_mul_of_nonneg_right r (sq_nonneg (√(eps s)-√(eps q)))
    rw [mul_assoc,← mul_pow,show (√(eps s)+√(eps q))*(√(eps s)-√(eps q))=eps s-eps q by
      nlinarith [sq_sqrt b.le,sq_sqrt w.le]] at m
    have p := mul_le_mul_of_nonneg_left (root_touch s q)
      (by nlinarith : 0 ≤ 1-2*slope q*eps q)
    linarith only [m,p]
  have d : eps q*(1-slope q*eps q) + eps q*(1-2*slope q*eps q)*(q-s) ≤
      (q+1)*eps q := by
    have i : 0 ≤ eps q*(1-2*slope q*eps q) := mul_nonneg w.le (by nlinarith)
    linarith only [mul_nonneg i a, mul_nonneg (mul_nonneg l (sq_nonneg (eps q)))
      (show 0 ≤ 1+2*q by linarith)]
  apply d.trans
  have j : (q+1)*eps q = 1-slope q := by unfold slope; ring
  rw [j]
  have u : 0 ≤ slope q * (1+eps s) - 1 := by unfold slope; nlinarith [small a]
  nlinarith [mul_nonneg (sub_nonneg.mpr (small a)) u]

end ClockFlow.Rare
