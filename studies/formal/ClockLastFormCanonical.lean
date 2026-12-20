import Formal.ClockLastFormSpanning

/-!
Explicit unitary normal form for the entire pointed step, including the two-dimensional case. No additional unobserved block remains at maximal delay.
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

theorem forward (U : Mat X) (x : X → ℂ) (w : ℂ) (i : ℕ) :
    adjust w (SignWindow.run U x) (i+1) = w • (U *ᵥ adjust w (SignWindow.run U x) i) := by
  rw [adjust,adjust,SignWindow.next,pow_succ',Matrix.mulVec_smul,smul_smul]

theorem canonical (h : Fintype.card X = n+2)
    (c : Coordinates (SignWindow.run U x) n w a b z) (p : 0 < b) :
    Carries (step n a b z) (start n) U x
      (frame (adjust w (SignWindow.run U x)) n a b) w := by
  have u := adjusted c.source c.phase
  refine ⟨isometry u c.law p,complete u c.law p h,c.phase,?_,?_⟩
  · rw [LateSign.start,column]
    change adjust w (SignWindow.run U x) 0 = x
    rw [adjust,pow_zero,one_smul,SignWindow.zero]
  apply spanning (a:=a) (z:=z) p
  intro i j
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    show step n a b z *ᵥ orbit n a b z i = orbit n a b z (i+1)
      from (SignWindow.next _ _ _).symm,
    dates c.law p (by omega),dates c.law p (by omega),forward]

theorem normal (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2)
    (q : ∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) :
    ∃ a b z, 0 < a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ Complex.normSq z = 1 ∧
      (z^(n+1)).im ≠ 0 ∧ Equivalent (step n a b z) (start n) U x := by
  have l : Witness (SignWindow.run U x) (n+1) :=
    (LastWindow.threshold u e h (by omega)).mp q
  obtain ⟨w,a,b,z,c⟩ := LastWindow.model (SignWindow.clock u e) h.le l.1
  obtain ⟨r,p,_⟩ := interior c l.2
  refine ⟨a,b,z,r,p,c.law.norm,c.law.unit,?_,_,_,canonical h c p⟩
  intro j
  have v := c.signal
  rw [j,abs_zero,mul_zero] at v
  exact l.2 (abs_eq_zero.mp v)

end ClockNetwork.LastForm
