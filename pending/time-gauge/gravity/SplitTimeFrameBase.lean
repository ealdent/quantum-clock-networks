import SplitSliceMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Finite clock frames for arbitrary real energies -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

def phase (e t : ℝ) : ℂ := Complex.exp (-Complex.I * (e:ℂ) * (t:ℂ))

/-- Equal-weight time labels with exactly orthogonal energy columns.
The time labels can repeat. -/
structure TimeFrame {m : ℕ} (E : Fin m → ℝ) where
  n : ℕ
  pos : 0 < n
  time : Fin n → ℝ
  tight : ∀ i l, ∑ a, conj (phase (E i) (time a)) * phase (E l) (time a) =
    if i = l then (n:ℂ) else 0

namespace TimeFrame
variable {m : ℕ} {E : Fin m → ℝ}

/-- The measurement vector in the conjugate clock coordinates. -/
def tick (F : TimeFrame E) (a : Fin F.n) : ℓ²(Fin m,ℂ) :=
  stateOfFamily (fun i => (Real.sqrt F.n : ℂ)⁻¹ * phase (E i) (F.time a))
    (hasSum_fintype _).summable

@[simp] theorem tick_apply (F : TimeFrame E) (a : Fin F.n) (i : Fin m) :
    F.tick a i = (Real.sqrt F.n : ℂ)⁻¹ * phase (E i) (F.time a) := rfl

end TimeFrame

#print axioms phase
#print axioms TimeFrame
#print axioms TimeFrame.pos
#print axioms TimeFrame.tight
#print axioms TimeFrame.tick
#print axioms TimeFrame.tick_apply
end ADM.Split.Clock
