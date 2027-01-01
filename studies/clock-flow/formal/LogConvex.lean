import ClockFlow.LinearOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Approximate hyponormality makes the squared norm log-convex
after a quadratic correction. No lower spectral cutoff. -/
noncomputable section
namespace ClockFlow.Balance
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B J L K : E →L[ℝ] E} {x : E} {t δ : ℝ}

def Dominates (L K : E →L[ℝ] E) (δ : ℝ) :=
  ∀ y, ‖K y‖^2 ≤ ‖L y‖^2 + δ*‖y‖^2

def first (L : E →L[ℝ] E) (x : E) := 2 * inner ℝ x (L x)
def second (L : E →L[ℝ] E) (x : E) :=
  2*(inner ℝ x (L (L x))+inner ℝ (L x) (L x))

theorem quadratic (e : Energy B L K) (x : E) :
    first L x = inner ℝ x (L x+K x) := by
  rw [first,inner_add_right,real_inner_comm (K x) x,← e.adj,two_mul]

theorem curvature (e : Energy B L K) (p : Dominates L K δ) (x : E) :
    (first L x)^2 ≤ ‖x‖^2*(second L x+δ*‖x‖^2) := by
  have h := real_inner_mul_inner_self_le x (L x+K x)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← sq,← quadratic e] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [norm_add_sq_real,real_inner_comm,second,e.adj x (L x),real_inner_self_eq_norm_sq]
  linarith [p x]

variable [CompleteSpace E]

def slope (L : E →L[ℝ] E) (δ : ℝ) (x : E) (t : ℝ) :=
  first L (path L x t)/(‖path L x t‖^2)+δ*t

def bend (L : E →L[ℝ] E) (δ : ℝ) (x : E) (t : ℝ) :=
  log (‖path L x t‖^2) + δ*t^2/2

theorem dx (v : x ≠ 0) (L : E →L[ℝ] E) (δ t : ℝ) :
    HasDerivAt (bend L δ x) (slope L δ x t) t := by
  have k := (speed L x t).norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (live v L t)))
  convert k.add ((((hasDerivAt_id' t).fun_pow 2).const_mul δ).div_const 2) using 1
  simp [slope,first]
  ring

theorem ddx (v : x ≠ 0) (L : E →L[ℝ] E) (δ t : ℝ) :
    HasDerivAt (slope L δ x)
      ((second L (path L x t)*‖path L x t‖^2 - first L (path L x t)^2)/(‖path L x t‖^2)^2 + δ)
      t := by
  have m := ((speed L x t).inner ℝ (after L L x t)).const_mul 2
  have j := m.div (speed L x t).norm_sq (pow_ne_zero _ (norm_ne_zero_iff.mpr (live v L t)))
  convert j.add ((hasDerivAt_id' t).const_mul δ) using 1
  simp only [first,second,sq,mul_one]

theorem convexity (e : Energy B L K) (p : Dominates L K δ) (v : x ≠ 0) :
    Monotone (slope L δ x) := by
  apply monotone_of_hasDerivAt_nonneg (ddx v L δ)
  intro t
  dsimp only [Pi.zero_apply]
  rw [add_comm _ δ,← neg_le_iff_add_nonneg',le_div_iff₀ (by have := live v L t; positivity)]
  linarith [curvature e p (path L x t)]

end ClockFlow.Balance
