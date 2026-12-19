import Formal.ClockSelectorReflection

/-!
A full turn has two copies of the open path, with equal
endpoint values on either side of each seam. The sharp cyclic
Poincaré inequality therefore applies without a factor loss.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

def reflect (w : Cut m → ℂ) : Double m → ℂ := fun z => w (arc z)
def rate (m : ℕ) := Circle.baseRate (2*(m+1))

theorem double_total (w : Cut m → ℂ) : ∑ z, reflect w z = 2*∑ i, w i := by
  rw [double_sum,two_mul]
  simp only [reflect,arc_up,arc_down]

theorem double_mass (w : Cut m → ℂ) : weight (reflect w) = 2*weight w := by
  rw [weight,double_sum,two_mul]
  simp only [reflect,arc_up,arc_down,weight]

theorem double_cost (w : Cut m → ℂ) : weight (Circle.grad (reflect w)) = 2*strain w := by
  rw [← Circle.backwards,double_sum,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i => Complex.normSq (reflect w (down i)-reflect w (down i+1)))]
  simp only [next_up,next_down,at_top,at_bottom,reflect,arc_up,arc_down,sub_self,
    map_zero,add_zero,zero_add,two_mul]
  change strain w + _ = _
  congr 1
  unfold strain weight
  exact sum_congr rfl fun i _ => by rw [← neg_sub,Complex.normSq_neg]; rfl

theorem path_bound (hm : 0 < m) (w : Cut m → ℂ) (h : ∑ j, w j = 0) :
    rate m * weight w ≤ strain w := by
  haveI : Fact (2 < 2*(m+1)) := ⟨by omega⟩
  have a := Circle.cycle_bound (reflect w) ((double_total w).trans (by rw [h,mul_zero]))
  rw [double_mass,double_cost] at a
  unfold rate
  linarith

theorem rate_pos (hm : 0 < m) : 0 < rate m := by
  haveI : Fact (2 < 2*(m+1)) := ⟨by omega⟩
  exact Circle.base_pos

theorem rate_le (hm : 2 ≤ m) : rate m ≤ 1 :=
  (one_le_inv_iff₀.mp (Circle.cycle_factor (2*(m+1)) (by omega))).2

end ClockNetwork.Selection
