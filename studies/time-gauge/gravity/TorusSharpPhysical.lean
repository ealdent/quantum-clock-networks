import TorusSharpEndpoint
import TorusSharpClip
import TorusOrbitFlowShearOffset

/-! # Canonical translation is incompatible with the actual clipped shear on the neutral vacuum -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open NormalField ShearLift
open AntiWick.Infinite Osgood
open scoped NNReal

variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {j : D →ₗ[ℂ] ↥neutral} {U P : Op D} {x : D} {i : Fin 5}
  {h k M : ℝ} {A : Detector}

variable {ρ : TorusQuantum.Width}

def positionScale (ρ : TorusQuantum.Width) (h : ℝ) := Real.sqrt 2 * Real.sqrt h / ρ.val

theorem scale_pos (ρ : TorusQuantum.Width) (hh : 0 < h) :
    0 < positionScale ρ h :=
  div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hh)) ρ.property

def positionDetector (ha : 0 < a) (ρ : TorusQuantum.Width) (h : ℝ) (i : Fin 5) :=
  (shearDetector ha i (shearX ρ)).dilate (Real.sqrt h)

theorem position_value (ha : 0 < a) (ρ : TorusQuantum.Width) (h : ℝ) (i : Fin 5)
    (z : AllMode → ℂ) :
    (positionDetector ha ρ h i).value z = clipped a (positionScale ρ h) (z (.inl i)).re := by
  change TorusAtlas.Clip.single a (shearX ρ (Real.sqrt h • z (.inl i))) = _
  simp only [clipped,shearX,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Complex.reCLM_apply,Complex.smul_re,positionScale]
  congr 1
  ring

theorem position_data (ha : 0 < a) (ρ : TorusQuantum.Width) (h : ℝ) (i : Fin 5)
    (β : ScaleTT.Frame) (r : ℝ) (z : AllMode → ℂ) :
    (positionDetector ha ρ h i).value z =
      (TorusAtlas.Clip.data β ρ ha (Real.sqrt h) r z).2.1.1 i :=
  position_value ha ρ h i z

/-- This multiplies powers of the bounded physical operator, even if no
new operators are given for higher powers of the coordinate symbol. -/
theorem no_translation (ha : 0 < a) (hh : 0 < h) (hx : j x = vacuum)
    (hu : ∀ v, j (U v) = (positionDetector ha ρ h i).act (j v))
    (y : ↥neutral) (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ) :
    actAt h P U ≠ 1 := by
  have hk := scale_pos ρ hh
  exact no_plateau (clipped_continuous _ _) (clipped_le ha _)
    (position_value ha ρ h i) hx hu hh y ad (half_pos ha)
    (fun _ ht => clipped_plateau ha hk ht) (clipped_atBot ha hk)

theorem no_symmetric_momentum (ha : 0 < a) (hh : 0 < h) (hx : j x = vacuum)
    (hu : ∀ v, j (U v) = (positionDetector ha ρ h i).act (j v))
    (hp : NormalField.Sym j P) : actAt h P U ≠ 1 :=
  no_translation ha hh hx hu (j (P x)) (fun z => (hp x z).symm)

#print axioms scale_pos
#print axioms position_value
#print axioms position_data
#print axioms no_translation
#print axioms no_symmetric_momentum

end ADM.Quantum.Sharp
