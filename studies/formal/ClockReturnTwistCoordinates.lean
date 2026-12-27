import Formal.ClockReturnTwistWindow

/-!
Reorder the ordinary d coordinates as d−1 down to 1 and negate coordinate 0. In this basis the backwards shift followed on its input by a Hadamard has the real splitter form.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

abbrev Index (n : ℕ) := Fin (n+2)

def high (n : ℕ) : Index n := Fin.last (n+1)
def descending (n : ℕ) (i : Fin (n+1)) : Index n := ⟨n+1-i.val,by omega⟩

def vector (n : ℕ) : Space n → Index n → ℂ
  | none => -ket 0
  | some j => ket (descending n j)

def change (n : ℕ) : Matrix (Index n) (Space n) ℂ := fun i j => vector n j i

theorem bottom (n : ℕ) : descending n (Fin.last n) = 1 := by
  ext
  simp [descending]

theorem top (n : ℕ) : descending n 0 = high n := by
  ext
  simp [descending,high]

theorem positive (n : ℕ) (j : Fin (n+1)) : descending n j ≠ 0 := by
  rw [Ne,Fin.ext_iff,descending,Fin.val_zero]
  dsimp
  omega

theorem inj (n : ℕ) : Function.Injective (descending n) := by
  intro i j p
  rw [Fin.ext_iff,descending,descending] at p
  dsimp only at p
  exact Fin.ext (by omega)

theorem value (n : ℕ) (i : Space n) : change n *ᵥ ket i = vector n i := by
  funext j
  simp [Matrix.mulVec,dotProduct,ket,change]

theorem pointed (n : ℕ) : change n *ᵥ start n = ket (high n) := by
  rw [LateSign.start,LateSign.head,value,vector,top]

theorem zero (n : ℕ) : change n *ᵥ extra n = -ket 0 :=
  value n none

theorem last (n : ℕ) : change n *ᵥ endMode n = ket 1 := by
  rw [endMode,value,vector,bottom]

theorem finish {Y : Type} [Fintype Y] {B : Matrix Y X ℂ}
    (e : Fintype.card X = Fintype.card Y) (h : FrameShell.Iso B) : B * Bᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq e)).mp h

local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem orthonormal (n : ℕ) : FrameShell.Iso (change n) := by
  ext i j
  rw [Matrix.one_apply]
  change dot (vector n i) (vector n j) = _
  have r : vector n none = (-1:ℂ) • ket 0 := by rw [vector,neg_one_smul]
  cases i with
  | none =>
    cases j with
    | none => rw [r,dot_scale_l,dot_scale_r,LateSign.basis,if_pos rfl,if_pos rfl];simp
    | some j =>
      rw [r,vector,dot_scale_l,LateSign.basis,if_neg (positive n j).symm,if_neg (by simp),mul_zero]
  | some i =>
    cases j with
    | none =>
      rw [r,vector,dot_scale_r,LateSign.basis,if_neg (positive n i),if_neg (by simp),mul_zero]
    | some j =>
      rw [vector,vector,LateSign.basis]
      by_cases h : i=j
      · subst j;rw [if_pos rfl,if_pos rfl]
      rw [if_neg (fun e => h (inj n e)),if_neg (by simpa using h)]

end ClockNetwork.ReturnTwist
