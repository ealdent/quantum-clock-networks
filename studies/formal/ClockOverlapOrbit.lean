import Formal.ClockOverlapTwoPairs

/-! The unknown phase convention is consequential. Reversing it
while reversing the bias gives exchanged density matrices. This
is undetectable with any number of jointly exchange-blind copies. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Tomography ComplexConjugate
variable {V : Type}

abbrev Entries (V : Type) := (V × V) × (V × V)
def matrix (u : Double V) (x : Entries V) := entry u x.1 x.2

theorem inv : Function.Involutive (reverse (V := V)) := by
  intro x
  rfl

theorem tomography (u v : Double V) :
    even reverse (matrix u) = even reverse (matrix v) ∧
      double reverse (matrix u) = double reverse (matrix v) ↔
    matrix u = matrix v ∨ matrix u = matrix v ∘ reverse :=
  exactly _ _ _ inv

def opposite (u : Double V) (p : ℝ) : Double V := fun z =>
  Real.sqrt p * u z - (Complex.I * Real.sqrt (1-p)) * u z.swap

theorem phase (u : Double V) (p : ℝ) :
    matrix (opposite u (1-p)) = matrix (superpose u p) ∘ reverse := by
  have t (z) : opposite u (1-p) z = -Complex.I * superpose u p z.swap := by
    simp only [opposite,superpose,Prod.swap_swap,sub_sub_cancel]
    linear_combination (Real.sqrt (1-p) : ℂ) * u z * Complex.I_sq
  funext x
  simp only [matrix,Function.comp_apply,reverse,entry,t,map_mul,map_neg,Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

theorem anonymous_copies (u : Double V) (p : ℝ) (m : ℕ) (a : Fin m → Entries V) :
    many reverse (matrix (opposite u (1-p))) a = many reverse (matrix (superpose u p)) a := by
  have h := (tomography _ _).mpr (Or.inr (phase u p))
  exact Tomography.complete _ _ _ inv h.1 h.2 _ _

theorem extreme_copies {n : ℕ} (f : Wire.Word n → ℂ) (i j : Fin n)
    (m : ℕ) (a : Fin m → Entries (Wire.Word n)) :
    many reverse (matrix (wave i j f 0)) a = many reverse (matrix (wave i j f 1)) a := by
  have h := (tomography (wave i j f 0) (wave i j f 1)).mpr
    (Or.inr (funext fun x => endpoints f i j x.1 x.2))
  exact Tomography.complete _ _ _ inv h.1 h.2 _ _

end ClockNetwork.Overlap.Pair
