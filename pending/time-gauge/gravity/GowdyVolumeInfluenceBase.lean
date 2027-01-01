import GowdyVolumePropBase

/-! # Influence of a finite family of observables

A rate controls the double commutators using a common upper bound
on the single commutators. The observable at launch is the pullback
of a fixed bounded observable at the arrival time.
-/
noncomputable section
namespace ADM.Gowdy.VolumeInfluence
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}


def comm {D : Type*} [Mul D] [Sub D] (X Y : D) : D := X * Y - Y * X

/-- Local comparison of the force with the family of commutators. -/
def Rate (X : ι → E →L[ℂ] E) (H : E →L[ℂ] E) (L : ℝ) : Prop :=
  ∀ (Y : E →L[ℂ] E) (d : ℝ), 0 ≤ d → (∀ j, ‖comm (X j) Y‖ ≤ d) →
    ∀ i, ‖comm (comm (X i) H) Y‖ ≤ L * d

variable (M : Model E) (k a b : ℝ) (T : E →L[ℂ] E)

/-- Heisenberg pullback from b to a at fixed signed scale k. -/
def pull : E →L[ℂ] E :=
  (U M k a b).symm.toLinearIsometry.toContinuousLinearMap * T *
    (U M k a b).toLinearIsometry.toContinuousLinearMap

theorem pull_apply (x : E) :
    pull M k a b T x = (U M k a b).symm (T (U M k a b x)) := rfl

theorem pull_path :
    pull M k a b T = (path M k⁻¹).U 1 b a * T * (path M k⁻¹).U 1 a b := by
  apply ContinuousLinearMap.ext
  intro x
  rw [pull_apply,VolumeProp.reverse]
  rfl

theorem pull_adjoint :
    pull M k a b T = (U M k a b).toLinearIsometry.toContinuousLinearMap.adjoint * T *
      (U M k a b).toLinearIsometry.toContinuousLinearMap := by
  rw [pull_path,← (path M k⁻¹).U_adjoint 1 a b]
  rfl

theorem pull_self : pull M k b b T = T := by
  rw [pull_path,Path.U_self,one_mul,mul_one]

#print axioms comm
#print axioms Rate
#print axioms pull
#print axioms pull_apply
#print axioms pull_path
#print axioms pull_adjoint
#print axioms pull_self

end ADM.Gowdy.VolumeInfluence
