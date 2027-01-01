import Mathlib.Analysis.InnerProductSpace.Basic

/-! # State-independent finite spectral resolutions -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One operator-valued component per energy. The same components resolve
every vector, including vectors in the exterior zero eigenspace. -/
structure Device (A : H →L[ℂ] H) where
  m : ℕ
  E : Fin m → ℝ
  P : Fin m → H →L[ℂ] H
  distinct : Function.Injective E
  total : ∀ x, ∑ i, P i x = x
  eigen : ∀ i x, A (P i x) = (E i:ℂ) • P i x

#print axioms Device
end ADM.Split.Clock
