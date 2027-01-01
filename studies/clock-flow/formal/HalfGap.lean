import ClockFlow.DualGap

/-! Uniform gap for every exact finite compression and on every
finitely supported edge vector of the half-line. -/
noncomputable section
namespace ClockFlow.HalfLine
open Prediction Real Finset Filter Topology Sustained
variable {a q : ℝ}

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace Rates
variable (h : Rates a q)
include h

theorem gap (x : ℕ → Y) (m : ℕ) {r : ℝ} (e : r ∈ Set.Icc (cap a q m) (HalfLine.right a q m)) :
    dualEnergy a q x m r ∈ Set.Icc ((pole q-1)*norm2 x m) ((pole q+1)*norm2 x m) := by
  have u := (h.cap_pos _).le.trans e.1
  obtain ⟨p,s⟩ := abs_le.mp (h.centered x m)
  rw [dualEnergy,norm_weight (h.right_pos _).le] at p s
  rw [dualEnergy,norm_weight u]
  have v : HalfLine.right a q m-factor m ≤ r := by
    have t := mul_le_of_le_one_left (factor_pos m).le h.small.le
    exact le_trans (sub_le_sub_left t _) e.1
  exact ⟨by linarith [mul_le_mul_of_nonneg_right v (sq_nonneg ‖x m‖)],
    by linarith [mul_le_mul_of_nonneg_right e.2 (sq_nonneg ‖x m‖),
      mul_nonneg (factor_pos m).le (sq_nonneg ‖x m‖)]⟩

theorem inside (m : ℕ) : cap a q m ≤ HalfLine.right a q m :=
  sub_le_self _ (mul_pos h.pos (factor_pos m)).le

theorem compressed (x : ℕ → Y) (m : ℕ) :
    dualEnergy a q x m (cap a q m) ∈
      Set.Icc ((pole q-1)*norm2 x m) ((pole q+1)*norm2 x m) :=
  h.gap x m ⟨le_rfl,h.inside _⟩

theorem free (x : ℕ → Y) (m : ℕ) :
    dualEnergy a q x m (HalfLine.right a q m) ∈
      Set.Icc ((pole q-1)*norm2 x m) ((pole q+1)*norm2 x m) :=
  h.gap x m ⟨h.inside _,le_rfl⟩

theorem price : pole q-1 = (1-q)^2/(2*q) := by
  have p := h.pos
  rw [pole]
  field_simp
  ring

theorem positive_gap : 0 < pole q-1 := by
  rw [h.price]
  exact div_pos (pow_pos (sub_pos.mpr h.small) 2) (mul_pos two_pos h.pos)

end Rates
end ClockFlow.HalfLine
