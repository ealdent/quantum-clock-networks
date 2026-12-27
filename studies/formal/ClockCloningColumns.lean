import Formal.ClockCloningSplit

/-!
An input level pays exactly the sum of its loads in the separated
arrays. Contractivity is used only in this direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

variable (A : Matrix3 d)

theorem component (s : Shift d) (i : ZMod d) :
    column (cut A s) i = (packet A s).load i := by
  simp only [column,isolated A s _ _ Complex.normSq (map_zero _)]
  exact Equiv.sum_comp (Equiv.subRight (residue s))
    (fun q => Complex.normSq ((packet A s).z q i))

theorem partition (i : ZMod d) :
    ∑ s, (packet A s).load i = column A i := by
  simp only [← component,column]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [cut,apply_ite Complex.normSq]

def pieces (F : J → Matrix3 d) (p : J × Shift d) := packet (F p.1) p.2

theorem fit (F : J → Matrix3 d) (h : Contractive F) : Ensemble.fits (pieces F) := by
  intro i
  simp only [Fintype.sum_prod_type,pieces,partition]
  exact columns F h i

theorem mass_total (F : J → Matrix3 d) :
    Ensemble.amount (pieces F) = ∑ r, ∑ i, column (F r) i := by
  rw [Ensemble.amount,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [pieces,← Piece.sum_load]
  rw [sum_comm]
  simp only [partition]

end ClockNetwork.Cloning
