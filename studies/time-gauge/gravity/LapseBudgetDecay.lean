import LapseBudgetGraph

/-! # Normalization by the critical power of the spatial frequency -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}
variable {S : Type} [CommRing S] {w : Waves 3 S} {t : Study S E}
variable {g : Mode → ℝ} {out : S → S → E}

def decay (k : Mode) : ℝ := 1 / Real.sqrt (height k^7)

theorem decay_pos (k : Mode) : 0 < decay k := by
  have hp := height_pos k
  unfold decay
  positivity

theorem decay_le (k : Mode) : decay k ≤ 1 := by
  have hp := Real.one_le_sqrt.mpr (one_le_pow₀ (height_one k) (n:=7))
  exact (one_div_le_one_div_of_le one_pos hp).trans_eq one_div_one

theorem decay_sq (k : Mode) : charge k^2 = cost (height k) * decay k^2 := by
  have hp := height_pos k
  rw [← charge_seven,decay,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem excess_bound {j : Test} {B : ℝ}
    (h : ∀ k, ‖decay k • out (advance w j) (labelAt w j k)‖ ≤ B) :
    Summable (excess w out j (B^2)) := by
  suffices excess w out j (B^2) = fun _ => 0 by rw [this]; exact summable_zero
  funext k
  have hk := pow_le_pow_left₀ (norm_nonneg _) (h k) 2
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hk
  rw [excess,max_eq_right]
  apply sub_nonpos.mpr
  rw [decay_sq,mul_assoc,mul_comm (B^2)]
  exact mul_le_mul_of_nonneg_left hk (cost_pos (height_pos k)).le

#print axioms decay_pos
#print axioms decay_le
#print axioms decay_sq
#print axioms excess_bound

end ADM.LapseShell.Budget
