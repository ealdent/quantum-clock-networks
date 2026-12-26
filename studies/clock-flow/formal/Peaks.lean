import ClockFlow.Rigidity
import Mathlib.Order.Interval.Finset.Fin

/-! Label the alternating extrema and determine the signs of the
Lagrange denominators. These signs ensure positive spectral masses. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Real
variable {m : ℕ} {t : ℝ}

def grid (j : Fin (m+1)) := cos ((j.val:ℝ)*π/m)
def factor (j : Fin (m+1)) (t : ℝ) := ∏ i ∈ univ.erase j, (t-grid i)
def lagrange (j : Fin (m+1)) (t : ℝ) := factor j t / factor j (grid j)

theorem grid_decreases (hm : 0 < m) : StrictAnti (grid (m := m)) := by
  have a : (0:ℝ) < m := by exact_mod_cast hm
  have mem (j : Fin (m+1)) : (j.val:ℝ)*π/m ∈ Set.Icc (0:ℝ) π := by
    have h : (j.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨by positivity,(div_le_iff₀ a).mpr (by rw [mul_comm π]; gcongr)⟩
  intro i j h
  apply strictAntiOn_cos (mem _) (mem _)
  gcongr
  exact h

theorem grid_wave (hm : 0 < m) (j : Fin (m+1)) : wave m (grid j) = (-1)^j.val := by
  have a : (0:ℝ) < m := by exact_mod_cast hm
  rw [grid,on_circle,mul_div_cancel₀ _ a.ne']
  simpa using cos_add_nat_mul_pi 0 j.val

theorem grid_band (j : Fin (m+1)) : |grid j| ≤ 1 := abs_cos_le_one _

theorem grid_sign (hm : 0 < m) (j : Fin (m+1)) :
    0 < wave m (grid j) * factor j (grid j) := by
  let a := Iio j
  let b := Ioi j
  have e : univ.erase j = a ∪ b := by ext i; simp [a,b]
  have d : Disjoint a b := disjoint_left.mpr fun i p q =>
    (mem_Iio.mp p).not_gt (mem_Ioi.mp q)
  have x : 0 < ∏ i ∈ a, -(grid j-grid i) := by
    apply prod_pos
    intro i hi
    exact neg_pos.mpr (sub_neg.mpr (grid_decreases hm (mem_Iio.mp hi)))
  have y : 0 < ∏ i ∈ b, (grid j-grid i) := by
    apply prod_pos
    intro i hi
    exact sub_pos.mpr (grid_decreases hm (mem_Ioi.mp hi))
  rw [prod_neg (fun i => grid j-grid i),show a.card = j.val from Fin.card_Iio j] at x
  rw [grid_wave hm,factor,e,prod_union d,← mul_assoc]
  exact mul_pos x y

theorem grid_mass (hm : 0 < m) (ht : 1 < t) (j : Fin (m+1)) :
    0 < wave m (grid j) * lagrange j t := by
  have a : 0 < factor j t := prod_pos fun i _ =>
    sub_pos.mpr ((abs_le.mp (grid_band i)).2.trans_lt ht)
  have b := grid_sign hm j
  have c : factor j (grid j) ≠ 0 := by intro e; rw [e,mul_zero] at b; exact lt_irrefl _ b
  rw [lagrange,← mul_div_assoc]
  apply pos_of_mul_pos_left _ (sq_nonneg (factor j (grid j)))
  convert mul_pos b a using 1
  field_simp

end ClockFlow.Distance
