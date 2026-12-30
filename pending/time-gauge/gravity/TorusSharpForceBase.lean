import TorusSharpFreeCanonical
import TorusOsgoodTurn

/-! # Directional forces of bounded physical symbols on the countable tower -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral ket law matrix coeff)
open Osgood (Detector axis Line)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Differentiate the detector in a *raw complex label*, with all spectators held fixed.
Only the indicated real direction is required. -/
def SlotDeriv (i : Fin 5) (a : ℂ) (A B : Detector) : Prop :=
  ∀ z, HasDerivAt (fun t : ℝ => A.value (z + t • axis (mode i) a)) (B.value z) 0

variable {i : Fin 5} {a : ℂ} {A B C : Detector}

theorem SlotDeriv.unique (h : SlotDeriv i a A B) (k : SlotDeriv i a A C) :
    B.value = C.value :=
  funext fun z => (h z).unique (k z)

theorem SlotDeriv.unique_act (h : SlotDeriv i a A B) (k : SlotDeriv i a A C) :
    B.act = C.act := by
  have e : B.toProbe.op = C.toProbe.op := Osgood.Probe.same (congrFun (h.unique k))
  exact ContinuousLinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun e v.val)

/-- A derivative in a zero-charge slot is itself translation invariant,
before assuming any bound or measurability on the derivative. -/
theorem slot_invariant {b : (AllMode → ℂ) → ℝ}
    (h : ∀ z, HasDerivAt (fun t : ℝ => A.value (z + t • axis (mode i) a)) (b z) 0)
    (k : Fin 3) : AntiWick.Invariant (AntiWick.Infinite.component k) b := by
  intro t z
  have he (r : ℝ) : A.value (AntiWick.turn (AntiWick.Infinite.component k) t z +
      r • axis (mode i) a) = A.value (z + r • axis (mode i) a) := by
    have e := A.invariant k t (z + r • axis (mode i) a)
    rw [Osgood.turn_axis] at e
    simpa [Bargmann.phase,mode,AntiWick.Infinite.component] using e
  have h' := h (AntiWick.turn (AntiWick.Infinite.component k) t z)
  simp_rw [he] at h'
  exact h'.unique (h z)

#print axioms SlotDeriv.unique
#print axioms SlotDeriv.unique_act
#print axioms slot_invariant
end ADM.Quantum.Sharp.Free
