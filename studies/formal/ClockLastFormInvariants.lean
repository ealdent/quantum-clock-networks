import Formal.ClockLastFormRelation

/-!
The return modulus and oriented triangle are unchanged by unitary identification and a global step phase.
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
variable {B : Matrix Y X ℂ} {D : Matrix Z Y ℂ} {u : Z → ℂ}

theorem Carries.all (c : Carries U x V v B w) (i : ℕ) :
    B *ᵥ SignWindow.run U x i = w^i • SignWindow.run V v i := by
  induction i with
  | zero => rw [SignWindow.zero,SignWindow.zero,c.first,pow_zero,one_smul]
  | succ i ih =>
    rw [SignWindow.next,Matrix.mulVec_mulVec,c.intertwine,Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,smul_smul,← pow_succ',SignWindow.next]

theorem Carries.returns (c : Carries U x V v B w) (i : ℕ) :
    lag (SignWindow.run U x) i = lag (adjust w (SignWindow.run V v)) i := by
  rw [SignWindow.lag,← ShellSign.inner c.iso,c.all,c.all]
  rfl

def data (U : Mat X) (x : X → ℂ) (t : ℕ) :=
  (‖lag (SignWindow.run U x) t‖,triangle (SignWindow.run U x) t t)

theorem Equivalent.invariant (e : Equivalent U x V v) (t : ℕ) :
    data U x t = data V v t := by
  obtain ⟨B,w,c⟩ := e
  have h : ‖w‖ = 1 := by
    have r := c.unit
    rw [Complex.normSq_eq_norm_sq] at r
    nlinarith [norm_nonneg w]
  unfold data
  refine Prod.ext ?_ ?_
  · change ‖lag (SignWindow.run U x) t‖ = ‖lag (SignWindow.run V v) t‖
    rw [c.returns,LastWindow.shifted,norm_mul,norm_pow,h,one_pow,one_mul]
  change triangle (SignWindow.run U x) t t = triangle (SignWindow.run V v) t t
  rw [← LastWindow.unchanged c.unit (SignWindow.run V v)]
  simp only [triangle,c.returns]

end ClockNetwork.LastForm
