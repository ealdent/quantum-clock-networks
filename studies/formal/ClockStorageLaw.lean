import Formal.ClockStorageError

/-!
A finite probability distribution may have repeated energy labels.
Evaluate one event after an arbitrary translation of the distribution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

structure Law (I : Type) [Fintype I] where
  level : I → ℝ
  prob : I → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1

namespace Law
variable (p : Law I)
def takes (A : Set ℝ) (x : ℝ) (i : I) := p.level i + x ∈ A
def mass (A : Set ℝ) (x : ℝ) := ∑ i, if p.takes A x i then p.prob i else 0
def footprint := univ.image p.level

theorem all : p.mass (p.footprint : Set ℝ) 0 = 1 := by
  rw [mass,← p.total]
  refine sum_congr rfl fun i _ => if_pos ?_
  simp [takes,footprint]

theorem below (A : Set ℝ) (x : ℝ) : p.mass A x ≤ 1 := by
  rw [mass,← p.total]
  exact sum_le_sum fun i _ => by split; exact le_rfl; exact p.nonneg i

theorem small : p.footprint.card ≤ Fintype.card I := card_image_le.trans_eq card_univ

theorem shift (A : Set ℝ) (x y : ℝ) :
    p.mass A (x+y) = p.mass {t | t+x ∈ A} y := by
  rw [mass,mass]
  apply sum_congr rfl
  intro i _
  simp only [takes,Set.mem_setOf_eq,add_assoc,add_comm x y]
end Law

end ClockNetwork.Storage
