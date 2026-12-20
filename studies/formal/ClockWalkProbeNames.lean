import Formal.ClockWalkProbeCancel

/-!
A k-bit name becomes a reduced string of k letters from the first three symbols, leaving the fourth as a separator. The bit selects one of the two choices different from the preceding symbol.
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

def dataOnly (l : List Letter) := ∀ i ∈ l, i ≠ 3

def digit (i : Letter) (b : Bool) : Letter :=
  if i = 0 then (if b then 1 else 2)
  else if i = 1 then (if b then 0 else 2)
  else if b then 0 else 1

theorem safe (i : Letter) (b : Bool) : digit i b ≠ i ∧ digit i b ≠ 3 := by
  fin_cases i <;> cases b <;> decide

theorem distinguish (i : Letter) : Function.Injective (digit i) := by
  intro a b h
  fin_cases i <;> cases a <;> cases b <;> first | rfl | exact False.elim (by revert h; decide)

def pack : List Bool → List Letter
  | [] => []
  | b :: w => digit ((pack w).headD 3) b :: pack w

theorem length (w : List Bool) : (pack w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [pack,List.length_cons,ih,List.length_cons]

theorem data (w : List Bool) : dataOnly (pack w) := by
  induction w with
  | nil => simp [dataOnly,pack]
  | cons b u ih =>
    rw [pack]
    intro i a
    rcases List.mem_cons.mp a with h|h
    · subst i
      exact (safe _ _).2
    exact ih i h

theorem clean (w : List Bool) : Reduced (pack w) := by
  induction w with
  | nil => exact .nil
  | cons b u ih =>
    rw [pack]
    cases e : pack u with
    | nil => exact .singleton _
    | cons a l =>
      rw [e] at ih
      exact List.isChain_cons_cons.mpr ⟨(safe a b).1,ih⟩

theorem unique : Function.Injective pack := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b <;> simp [pack] at *
  | cons x a ih =>
    rintro (_|⟨y,b⟩) h
    · simp [pack] at h
    rw [pack,pack,List.cons.injEq] at h
    obtain ⟨p,q⟩ := h
    obtain rfl := ih q
    rw [distinguish _ p]

end ClockNetwork.WalkProbe
