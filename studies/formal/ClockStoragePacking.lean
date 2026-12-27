import Formal.ClockStorageMovement

/-!
A single atom can hit each point of a finite set at most once
under a list of distinct translations. Average over all atoms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

namespace Law
variable (p : Law I) (A : Finset ℝ) (s : Y → ℝ) (g : Function.Injective s)
include g
theorem hits (i : I) :
    (univ.filter (fun j => p.takes A (s j) i)).card ≤ A.card := by
  apply card_le_card_of_injOn (fun j => p.level i + s j)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ e => g (add_left_cancel e)

theorem add_hits : (∑ j, p.mass A (s j)) ≤ (A.card:ℝ) := by
  simp only [mass]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, (A.card:ℝ) * p.prob i := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast p.hits A s g i) (p.nonneg i)
    _ = _ := by rw [← mul_sum,p.total,mul_one]

theorem packing {b : ℝ} (l : ∀ j, b ≤ p.mass p.footprint (s j)) :
    Fintype.card Y * b ≤ (p.footprint.card:ℝ) := by
  have t := (sum_le_sum (s:=univ) fun j _ => l j).trans (p.add_hits p.footprint s g)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using t
end Law

end ClockNetwork.Storage
