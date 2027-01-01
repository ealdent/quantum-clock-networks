import ClockFlow.LowTail
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An affine majorant for a reciprocal. It controls how much of
the input energy is still available after suppression of an overlap. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}

def left (s : ℝ) := s-2*(1-eps s)^2
def center (H : ℝ) := H-2+eps H

theorem left_nonneg (a : 0 ≤ s) : 0 ≤ left s := by
  have d (x : ℝ) : HasDerivAt left ((1-2*eps x)^2) x := by
    unfold left eps
    convert (hasDerivAt_id' x).sub (((((hasDerivAt_id' x).neg.exp).const_sub 1).fun_pow 2).const_mul 2)
      using 1
    simp only [Pi.neg_apply]
    ring
  have l : Monotone left := monotone_of_hasDerivAt_nonneg d (fun _ => sq_nonneg _)
  simpa [left,eps] using l a

theorem affine (h : 2 ≤ c) (t : 2 ≤ c+u) :
    c^2 ≤ (c+u)*(c+(exp (-2*u)-1)/2) := by
  have y : 0 ≤ c+u := by linarith
  by_cases k : 1 ≤ u
  · nlinarith [mul_nonneg y (exp_pos (-2*u)).le, mul_nonneg (show 0 ≤ c-2 by linarith)
      (show 0 ≤ u-1 by linarith)]
  have j := pow_le_pow_left₀ (show 0 ≤ -u+1 by linarith) (add_one_le_exp (-u)) 2
  rw [sq (exp _),← exp_add,show -u+-u = -2*u by ring] at j
  linarith only [mul_le_mul_of_nonneg_left j y,
    mul_nonneg (sq_nonneg u) (show 0 ≤ c+u-2 by linarith)]

theorem big (h : 128 ≤ H) : 2*H^2 ≤ exp (H-8) := by
  have k : 0 ≤ H/4 := by linarith
  have t : H/4 ≤ exp (H/4) := by linarith [add_one_le_exp (H/4)]
  have l := pow_le_pow_left₀ k t 3
  rw [pow_succ (exp _) 2,sq (exp _),← exp_add,← exp_add] at l
  have g : H/4+H/4+H/4 ≤ H-8 := by linarith
  nlinarith [exp_le_exp.mpr g,mul_nonneg (sq_nonneg H) (show 0 ≤ H-128 by linarith)]

theorem center_pos (h : 128 ≤ H) : 2 ≤ center H := by unfold center; linarith [eps_pos H]

theorem major (h : 128 ≤ H) (a : 0 ≤ s) :
    center H^2 ≤ (left s+eps H)*(center H+(exp (2*H)*eps s^2-1)/2) := by
  have p := center_pos h
  have i : exp (2*H)*eps s^2 = exp (-2*(s-H)) := by
    rw [eps,sq,← exp_add,← exp_add]
    congr 1
    ring
  have k := exp_pos (-2*(s-H))
  rw [i]
  by_cases d : 4 ≤ s
  · have t : 2 ≤ center H+(s-H) := by unfold center; linarith [eps_pos H]
    refine (affine p t).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    unfold center left
    nlinarith [small a,eps_pos s]
  have g : center H^2 ≤ H^2 := by
    apply pow_le_pow_left₀ (by linarith)
    unfold center
    linarith [small (show 0 ≤ H by linarith)]
  apply g.trans
  refine le_trans (b := eps H * (exp (-2*(s-H))/2)) ?_ ?_
  · rw [eps,← mul_div_assoc,← exp_add,le_div_iff₀ (by norm_num)]
    exact (show _ ≤ _ by rw [mul_comm]; exact big h).trans (exp_le_exp.mpr (by linarith))
  exact mul_le_mul (by linarith [left_nonneg a]) (by linarith) (by positivity)
    (add_nonneg (left_nonneg a) (eps_pos H).le)

end ClockFlow.Rare
