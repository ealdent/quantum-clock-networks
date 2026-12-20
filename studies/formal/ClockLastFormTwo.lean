import Formal.ClockLastFormOrientation

/-!
The sharp clocks constitute exactly two classes for every dimension. The representatives are inverses. Quotienting by reversal gives one class.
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

theorem pair (u : BasisChange U) (e : dot x x = 1) (d : Fintype.card X = n+2)
    (p : Top U x n) (j : BasisChange V) (l : dot v v = 1) (k : Fintype.card Y = n+2) :
    Top V v n ↔ Equivalent U x V v ∨ Equivalent Uᴴ x V v := by
  constructor
  · intro r
    have a := p.shape u e d
    have b := r.shape j l k
    have g : ‖lag (SignWindow.run U x) (n+1)‖ = ‖lag (SignWindow.run V v) (n+1)‖ :=
      a.1.trans b.1.symm
    have t : (triangle (SignWindow.run U x) (n+1) (n+1)).re =
        (triangle (SignWindow.run V v) (n+1) (n+1)).re := by rw [a.2,b.2,g]
    rcases abs_eq_abs.mp (p.2.trans r.2.symm) with f | f
    · exact Or.inl ((identify u e j l d k p.witness r.1).mpr (Prod.ext g (Complex.ext t f)))
    right
    apply (identify (CycleMaximum.dual u) e j l d k p.opposite.witness r.1).mpr
    unfold data
    rw [SignWindow.backwards,Complex.norm_conj,reversed,g]
    have y : conj (triangle (SignWindow.run U x) (n+1) (n+1)) =
        triangle (SignWindow.run V v) (n+1) (n+1) :=
      Complex.ext t (by rw [Complex.conj_im,f,neg_neg])
    rw [y]
  rintro (m|m)
  · exact (m.optimum n).mp p
  exact (m.optimum n).mp p.opposite

def representative (n : ℕ) := step n (stay (n+2)) (leak (n+2)) (LateSign.turn n)

theorem representatives (n : ℕ) :
    BasisChange (representative n) ∧ Top (representative n) (start n) n ∧
    Top (representative n)ᴴ (start n) n ∧
    ¬ Equivalent (representative n) (start n) (representative n)ᴴ (start n) := by
  obtain ⟨p,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  have q : Top (representative n) (start n) n :=
    ⟨fun i l e => LateSign.quiet _ _ _ l (by omega),LateSign.strength n h p⟩
  exact ⟨LateSign.valid n h (LateSign.turn_unit n),q,q.opposite,distinct q.witness⟩

theorem two_classes (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2) :
    Top U x n ↔ Equivalent (representative n) (start n) U x ∨
      Equivalent (representative n)ᴴ (start n) U x :=
  pair (representatives n).1 (LateSign.ready n) (LateSign.size n)
    (representatives n).2.1 u e h

theorem extremizers (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2)
    (s : ℕ) :
    ((∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) ∧
      LastSignal.success (SignWindow.run U x) s (s+(n+1)) (s+2*(n+1)) =
        LastSignal.best (n+2)) ↔
      Equivalent (representative n) (start n) U x ∨
      Equivalent (representative n)ᴴ (start n) U x := by
  rw [← two_classes u e h,LastSignal.success,LastSignal.center (SignWindow.clock u e),
    LastSignal.best,add_right_inj,div_left_inj' (by positivity : Real.sqrt 3 ≠ 0)]
  refine ⟨fun p => ⟨?_,p.2⟩,fun p => ⟨p.threshold u e h,p.2⟩⟩
  exact ((LastWindow.threshold u e h (by omega)).mp p.1).1

end ClockNetwork.LastForm
