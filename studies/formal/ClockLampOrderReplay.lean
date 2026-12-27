import Formal.ClockLampOrderUniform

/-!
Move any finite clock rule to any requested order and separation.
At fixed nonzero coupling, the same exact replacement works
for all systems and all payload measurements on this spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit
variable {A Y : Type} [Fintype A] [Fintype Y] {a ε : ℝ}
variable {D : Rule levels a (A ⊕ Y)} {p : Pattern A (Fin 28)}
variable {R : Rule levels a A}

def Matches (R : Rule levels a A) (D : Rule levels a (A ⊕ Y)) (δ : ℝ) :=
  ∃ ε, 0 < ε ∧ tolerance ε < δ ∧ Copy (phases R) ε D

theorem distinct {o : A → ℕ} {d : ℝ} (q : Copy (phases R) ε D) (m : Function.Injective o)
    (p : 0 ≤ d) (j : Ordered o d (main D)) (w : ∀ i k, D.time (.inr i) + d < main D k) :
    Function.Injective D.time := by
  rintro (i|i) (k|k) t
  · change main D i = main D k at t
    rcases lt_trichotomy (o i) (o k) with e|e|e
    · linarith [j k i e]
    · exact congrArg Sum.inl (m e)
    linarith [j i k e]
  · change main D i = _ at t
    linarith [w k i]
  · change _ = main D k at t
    linarith [w i k]
  exact congrArg Sum.inr (q.distinct t)

theorem replay (R : Rule levels a A) (h : a ≠ 0) (o : A → ℕ) (m : Function.Injective o)
    (z : ℝ) {d δ : ℝ} (p : 0 ≤ d) (v : 0 < δ) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a (A ⊕ Y)), Matches R D δ ∧
      Fintype.card Y ≤ 745 ∧ Function.Injective D.time ∧
      (∀ i, D.time i < z) ∧ Ordered o d (main D) ∧
      ∀ i k, D.time (.inr i) + d < main D k := by
  have e : 0 < δ/1493 := by positivity
  obtain ⟨Y,y,D,c,g,j,w⟩ := schedule h (complete R) (reachable R) e o z p
  exact ⟨Y,y,D,⟨_,e,(small e).trans_lt (by linarith),c⟩,c.size,
    distinct c m p j w,g,j,w⟩

end ClockNetwork.LampOrder
