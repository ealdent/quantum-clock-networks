import ModularTime.BackOrbit

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A : Detector H} {B : Detector K} {m : ℕ}

/-- An actual finite stationary reference. No regularity of its matrix elements
beyond strong continuity of the unitary group. -/
theorem certify [FiniteDimensional ℂ H] (T : Orbit A) (b : Strong B) (m : ℕ) :
    Test A B m ↔ Agree A.amp B.amp m ∨ Agree A.amp (fun w => conj (B.amp w)) m :=
  experiment (T.regular m) T.stationary (b.varies m)

/-- The stationary case, with no dimension, energy or spectrum bound on the rival. -/
theorem stationary [FiniteDimensional ℂ H] (T : Orbit A) (S : Orbit B) (m : ℕ) :
    Test A B m ↔ Agree A.amp B.amp m ∨ Agree A.amp (fun w => conj (B.amp w)) m :=
  certify T S.projected m

end ModularTime.ReturnTest

