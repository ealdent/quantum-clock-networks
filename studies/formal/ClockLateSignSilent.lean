import Formal.ClockLateSignMask

/-!
A single unitary matches the two chronological lists before the last return. Any experiment using only these dates, even with repeats or unrestricted effects, has some adverse frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)

theorem phases (h : a^2+b^2=1) (k : Complex.normSq z = 1) (p : m ≤ 2*(n+1)) :
    Initial m (orbit n a b z) (SignWindow.run (step n a b z).conjTranspose (start n))
      (correction (n+1) z) := by
  refine ⟨fun i => ?_,?_⟩
  · rw [correction,map_pow,map_pow,k,one_pow,one_pow]
  intro i q j e
  rcases le_total i j with r|r
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le r
    exact fit_forward h k (by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le r
  exact other (fit_forward h k (by omega))

theorem too_early (h : a^2+b^2=1) (k : Complex.normSq z = 1) (p : m ≤ 2*(n+1)) :
    ¬Direction (step n a b z) (start n) m :=
  (phase_match (source n h k) (opposite (valid n h k) (ready n))).mpr ⟨_,phases h k p⟩

theorem selected (h : a^2+b^2=1) (k : Complex.normSq z = 1) {I : Type} [Fintype I]
    (j : I → ℕ) (p : ∀ i, j i < 2*(n+1)) (M : Operator (I → Space n)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M ((orbit n a b z) ∘ j)
      ((SignWindow.run (step n a b z).conjTranspose (start n)) ∘ j) U ≤ 1/2 := by
  have q := phases h k (le_refl (2*(n+1)))
  refine stopped (c:=correction (n+1) z ∘ j) ?_ M
  exact ⟨fun i => q.1 _,fun i l => q.2 _ (p i) _ (p l)⟩

end ClockNetwork.LateSign
