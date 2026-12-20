import Formal.ClockLastFormIdentify

/-!
The nondegenerate splitter with nonreal accumulated phase characterizes maximal delay in both directions.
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

theorem Equivalent.gap (h : Equivalent U x V v) (t : ℕ) :
    Gap (SignWindow.run U x) t ↔ Gap (SignWindow.run V v) t := by
  unfold Gap
  have r (k : ℕ) : lag (SignWindow.run U x) k = 0 ↔ lag (SignWindow.run V v) k = 0 := by
    have a : ‖lag (SignWindow.run U x) k‖ = ‖lag (SignWindow.run V v) k‖ :=
      congrArg Prod.fst (h.invariant k)
    exact (norm_eq_zero.symm.trans ((iff_of_eq (congrArg (· = (0:ℝ)) a)).trans norm_eq_zero))
  simp only [r]

theorem Equivalent.product (h : Equivalent U x V v) (t : ℕ) :
    triangle (SignWindow.run U x) t t = triangle (SignWindow.run V v) t t :=
  congrArg Prod.snd (h.invariant t)

theorem Equivalent.witness (h : Equivalent U x V v) (t : ℕ) :
    Witness (SignWindow.run U x) t ↔ Witness (SignWindow.run V v) t := by
  rw [Witness,Witness,h.gap,h.product]

theorem classification (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2) :
    (∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) ↔
    ∃ a b z, 0 < a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ Complex.normSq z = 1 ∧
      (z^(n+1)).im ≠ 0 ∧ Equivalent (step n a b z) (start n) U x := by
  refine ⟨normal u e h,?_⟩
  rintro ⟨a,b,z,p,q,r,_,d,k⟩
  apply (LastWindow.threshold u e h (by omega)).mpr
  apply (k.witness (n+1)).mp
  refine ⟨fun i l y => LateSign.quiet a b z l (by omega),?_⟩
  apply abs_pos.mp
  change 0 < |(triangle (orbit n a b z) (n+1) (n+1)).im|
  rw [LateSign.signal n r,abs_of_pos p]
  exact mul_pos (by positivity) (abs_pos.mpr d)

end ClockNetwork.LastForm
