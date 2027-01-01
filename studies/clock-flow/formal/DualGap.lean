import ClockFlow.FreeDual

/-! Direct quadratic-form proof of the positive band of the clock.
Free and aggregated endpoints use the same estimate. -/
noncomputable section
namespace ClockFlow.HalfLine
open Prediction Real Finset Filter Topology Sustained
variable {a q : ℝ}

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def dualStep (a q : ℝ) (j : ℕ) (x y : Y) :=
  √(left a q (j+1)) • y - √(right a q j) • x

def norm2 (x : ℕ → Y) (m : ℕ) := ∑ j ∈ range (m+1), ‖x j‖^2

def interior (a q : ℝ) (x : ℕ → Y) (m : ℕ) :=
  ‖√(left a q 0) • x 0‖^2 + ∑ j ∈ range m, ‖dualStep a q j (x j) (x (j+1))‖^2

def dualEnergy (a q : ℝ) (x : ℕ → Y) (m : ℕ) (r : ℝ) :=
  interior a q x m + ‖√r • x m‖^2

theorem norm_weight {a : ℝ} (h : 0 ≤ a) (x : Y) : ‖√a • x‖^2 = a * ‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt h]

namespace Rates
variable (h : Rates a q)
include h

theorem one_step (j : ℕ) (x y : Y) :
    |‖dualStep a q j x y‖^2 -
    (HalfLine.right a q j*‖x‖^2+HalfLine.left a q (j+1)*‖y‖^2)| ≤
    factor j*‖x‖^2 + 1/2*‖y‖^2 := by
  have p := h.right_pos j
  have u := h.left_pos (j+1)
  let c := √(HalfLine.left a q (j+1)) * √(HalfLine.right a q j)
  have z : c^2 = factor j/2 := by
    unfold c
    rw [mul_pow,sq_sqrt p.le,sq_sqrt u.le,mul_comm,h.off]
  have k : 2*c*‖y‖*‖x‖ ≤ factor j*‖x‖^2 + 1/2*‖y‖^2 := by
    linarith only [sq_nonneg (2*c*‖x‖-‖y‖),congrArg (fun v => v*‖x‖^2) z]
  rw [dualStep,norm_sub_sq_real,norm_weight p.le,norm_weight u.le,
    real_inner_smul_left,real_inner_smul_right]
  have e := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y x)
    (show 0 ≤ 2*c by unfold c; positivity)
  have w := abs_le.mp (le_refl |inner ℝ y x|)
  have t := mul_le_mul_of_nonneg_left w.1 (show 0 ≤ 2*c by unfold c; positivity)
  have v := mul_le_mul_of_nonneg_left w.2 (show 0 ≤ 2*c by unfold c; positivity)
  unfold c at *
  exact abs_le.mpr (by constructor <;> linarith)

theorem centered (x : ℕ → Y) (m : ℕ) :
    |dualEnergy a q x m (HalfLine.right a q m)-pole q*norm2 x m| ≤
      norm2 x m-factor m*‖x m‖^2 := by
  induction m with
  | zero =>
    rw [dualEnergy,interior,sum_range_zero,norm_weight (h.left_pos _).le,
      norm_weight (h.right_pos _).le,norm2,sum_range_succ,sum_range_zero,factor]
    rw [← h.diagonal 0]
    ring_nf
    simp
  | succ m ih =>
    have e := h.one_step m (x m) (x (m+1))
    have d := congrArg (fun c : ℝ => c*‖x (m+1)‖^2) (h.diagonal (m+1))
    rw [dualEnergy,norm_weight (h.right_pos _).le] at ih ⊢
    rw [interior] at ih
    rw [interior,sum_range_succ,show norm2 x (m+1) = norm2 x m+‖x (m+1)‖^2
      by rw [norm2,norm2,sum_range_succ],factor]
    obtain ⟨e1,e2⟩ := abs_le.mp e
    obtain ⟨h1,h2⟩ := abs_le.mp ih
    exact abs_le.mpr (by constructor <;> linarith)

end Rates
end ClockFlow.HalfLine
