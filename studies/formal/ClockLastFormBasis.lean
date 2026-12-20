import Formal.ClockLastFormResidual

/-!
The orbit segment and its normalized residual constitute a complete orthonormal basis in dimension t+1, even for t=1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

def columns (f : ℕ → X → ℂ) (n : ℕ) (a b : ℝ) : Space n → X → ℂ
  | some i => f i.val
  | none => residual f (n+1) a b

def frame (f : ℕ → X → ℂ) (n : ℕ) (a b : ℝ) : Matrix X (Space n) ℂ :=
  fun x j => columns f n a b j x

section
local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem orthonormal (u : Orbit f) (c : Split f (n+1) a b z) (p : 0 < b) (i j : Space n) :
    dot (columns f n a b i) (columns f n a b j) = if i=j then 1 else 0 := by
  cases i with
  | none =>
    cases j with
    | none => rw [if_pos rfl]; exact normalized u c p (by omega)
    | some j =>
      rw [if_neg (by simp),← dual,show dot (columns f n a b (some j)) (columns f n a b none) = 0
        from orthogonal u c j.isLt,map_zero]
  | some i =>
    cases j with
    | none => rw [if_neg (by simp)]; exact orthogonal u c i.isLt
    | some j =>
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]; exact u.normal _
      rw [if_neg (by simpa using h)]
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun r => h (Fin.ext r)) with v|v
      · exact LastWindow.quiet u c.gap v (by omega)
      rw [← dual]
      exact (congrArg (conj : ℂ → ℂ) (LastWindow.quiet u c.gap v (by omega))).trans (map_zero _)

theorem isometry (u : Orbit f) (c : Split f (n+1) a b z) (p : 0 < b) :
    Iso (frame f n a b) := by
  ext i j
  rw [Matrix.one_apply]
  exact orthonormal u c p i j

theorem complete (u : Orbit f) (c : Split f (n+1) a b z) (p : 0 < b)
    (h : Fintype.card X = n+2) : frame f n a b * (frame f n a b)ᴴ = 1 := by
  have e : Space n ≃ X := Fintype.equivOfCardEq ((LateSign.size n).trans h.symm)
  exact (Matrix.mul_eq_one_comm_of_equiv e).mp (isometry u c p)

end

omit [Fintype X] in
theorem column (f : ℕ → X → ℂ) (n : ℕ) (a b : ℝ) (j : Space n) :
    frame f n a b *ᵥ ket j = columns f n a b j := by
  funext k
  simp [Matrix.mulVec,dotProduct,ket,frame]

end ClockNetwork.LastForm
