import ClockFlow.Polar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A real two-component realization of the extremal polynomial
with one prescribed zero. Coefficients of its quotient by 1-z
and a companion have a summed squared-norm budget. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

def rot (t : ℝ) (x y : ℝ) : ℝ × ℝ :=
  (cos t*x - sin t*y, sin t*x + cos t*y)

theorem rot_norm (t x y : ℝ) :
    (rot t x y).1^2 + (rot t x y).2^2 = x^2 + y^2 := by
  unfold rot
  dsimp
  linear_combination (x^2+y^2)*sin_sq_add_cos_sq t

def angles (t : ℝ) (j : ℕ) := (j+1:ℝ)*t

def charge (r : ℝ) (v : ℕ → ℝ × ℝ) : ℕ → ℝ
  | 0 => -r
  | k+1 => (v k).2

def line (t : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ => (0,0)
  | j+1 => fun k => rot t (line t j k).1 (charge (sin (angles t j)) (line t j) k)

theorem vanish (h : j ≤ k) : line t j k = (0,0) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [line,rot,charge,ih (k := k) (by omega),ih (k := k+1) (by omega)]
      simp

theorem initial (t : ℝ) (j : ℕ) :
    (line t j 0).1 = cos t^(j+1)-cos (angles t j) := by
  induction j with
  | zero => simp [line,angles]
  | succ j ih =>
    simp only [line,rot,charge,ih]
    rw [show angles t (j+1)=angles t j+t by simp [angles]; ring,
      cos_add,pow_succ (cos t) (j+1)]
    ring

theorem budget (t : ℝ) (j : ℕ) :
    ∑ k ∈ range j, ((line t j k).1^2 + (line t j k).2^2) =
      ∑ k ∈ range j, sin (angles t k)^2 := by
  induction j with
  | zero => exact rfl
  | succ j ih =>
    simp only [line,rot_norm]
    rw [sum_add_distrib,sum_range_succ (fun k => (line t j k).1^2),
      vanish (le_refl j),sum_range_succ' (fun k => (charge _ (line t j) k)^2),
      sum_range_succ (fun k => sin (angles t k)^2),← ih,sum_add_distrib]
    simp only [charge,neg_sq]
    ring

theorem funds (t : ℝ) (j : ℕ) :
    ∑ k ∈ range j, (line t j k).1^2 ≤ (j:ℝ) := by
  calc
    _ ≤ ∑ k ∈ range j, ((line t j k).1^2 + (line t j k).2^2) :=
      sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := budget t j
    _ ≤ ∑ _k ∈ range j, (1:ℝ) := sum_le_sum fun _ _ => sin_sq_le_one _
    _ = _ := by simp

end ClockFlow.FiniteSignal
