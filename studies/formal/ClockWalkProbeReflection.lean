import Formal.ClockWalkProbeNames

/-!
An event with a name w acts by conjugating the separator gate by the name product. This remains one Hermitian unitary per edge, in either direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}
variable {E : Type} {M : E → Mat Bit} {u v : List E} {n : ℕ}
variable {r s : List Letter} {k : ℕ}

def reflect : List Letter → Mat Bit
  | [] => gate 3
  | i::l => gate i * reflect l * gate i

theorem fixed (l : List Letter) : (reflect l)ᴴ = reflect l := by
  induction l with
  | nil => exact hermitian 3
  | cons a w ih =>
    rw [reflect,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hermitian,ih,Matrix.mul_assoc]

theorem change_basis (l : List Letter) : BasisChange (reflect l) := by
  induction l with
  | nil => exact valid 3
  | cons a w ih =>
    rw [reflect]
    exact UnitaryAverage.compose (UnitaryAverage.compose (valid a) ih) (valid a)

theorem twice (l : List Letter) : reflect l * reflect l = 1 := by
  have h := change_basis l
  rw [BasisChange,fixed] at h
  rw [h]
  ext x y
  by_cases a : x = y <;> simp [Matrix.one_apply,a]

theorem action (l : List Letter) (z : Qubit) :
    reflect l *ᵥ z = act gate l (gate 3 *ᵥ act gate l.reverse z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [reflect,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih,List.reverse_cons,append,
      act,act,act]

theorem after (a : dataOnly r) (h : Reduced r) (b : Reduced (3::s)) :
    Reduced (r++3::s) := by
  apply List.isChain_append.mpr
  refine ⟨h,b,fun i w j e => ?_⟩
  have l : 3 = j := by simpa using e
  exact l ▸ a i (List.mem_of_mem_getLast? w)

theorem before (a : dataOnly r) (h : Reduced r) (b : r ≠ []) (e : Reduced (3::s)) :
    Reduced (3::(r++3::s)) := by
  obtain _|⟨i,v⟩ := r
  · exact (b rfl).elim
  exact List.isChain_cons_cons.mpr ⟨Ne.symm (a i (by simp)),after a h e⟩

end ClockNetwork.WalkProbe
