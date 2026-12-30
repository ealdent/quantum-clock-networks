import TorusSharpReading
import TorusSharpPhysical

/-! # Two bounded meters of the clipped data -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}

open AntiWick.Infinite (AllMode vacuum)
open TorusAtlas.Clip (data)

/-- Saturation is applied before quantization. -/
def meterAt (ha : 0 < a) (k : ℝ) (i : Fin 5) (L : ℂ →L[ℝ] ℝ) : Detector where
  value z := meter a k (L (z (.inl i)))
  measurable := (meter_continuous a k).measurable.comp
    (L.continuous.measurable.comp (measurable_pi_apply _))
  cap := a/2
  bounded _ := meter_bound ha k _
  invariant _ _ _ := by
    simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]

def momentumScale (ρ : TorusQuantum.Width) (h : ℝ) := Real.sqrt 2 * Real.sqrt h * ρ.val

theorem momentum_pos (ρ : TorusQuantum.Width) (hh : 0 < h) :
    0 < momentumScale ρ h :=
  mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hh)) ρ.property

theorem scale_pair (ρ : TorusQuantum.Width) (hh : 0 < h) :
    positionScale ρ h * momentumScale ρ h = 2*h := by
  have hn := ρ.property.ne'
  unfold positionScale momentumScale
  field_simp
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sq_sqrt hh.le,
    congrArg₂ (· * ·) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)) (Real.sq_sqrt hh.le)]

variable (ha : 0 < a) (ρ : TorusQuantum.Width) (h : ℝ) (i : Fin 5)

def meterQ := meterAt ha (positionScale ρ h) i Complex.reCLM
def meterP := meterAt ha (momentumScale ρ h) i Complex.imCLM

theorem meterQ_data (β : ScaleTT.Frame) (r : ℝ) (z : AllMode → ℂ) :
    (meterQ ha ρ h i).value z = saturate a ((data β ρ ha (Real.sqrt h) r z).2.1.1 i) := rfl

theorem meterP_data (β : ScaleTT.Frame) (r : ℝ) (z : AllMode → ℂ) :
    (meterP ha ρ h i).value z = saturate a ((data β ρ ha (Real.sqrt h) r z).2.2.1 i) := rfl

def readingQ : Reading ha (positionScale ρ h) i (meterQ ha ρ h i) (Q i) 2 where
  sector := spectator i
  phase _ := 1
  nonzero _ := one_ne_zero
  basis μ := by rw [spectator_number,one_smul]
  step μ := by rw [spectator_ladder,one_smul,Complex.ofReal_ofNat]
  maps μ v := spectator_real i μ (meter_continuous _ _) (meter_bound ha _)
    _ (fun _ => rfl) v

def readingP (hh : 0 < h) :
    Reading ha (momentumScale ρ h) i (meterP ha ρ h i) (P h i) h⁻¹ where
  sector μ := (spectator i μ).comp rot.toLinearIsometry
  phase μ := Complex.I ^ num i μ
  nonzero _ := pow_ne_zero _ Complex.I_ne_zero
  basis μ := by
    change spectator i μ (rot (number (num i μ))) = _
    have he (n : ℕ) : rot (number n) = Complex.I ^ n • number n := by
      rw [number,rot_basis,Multiset.card_replicate]
    rw [he,map_smul,spectator_number]
  step μ := by
    change spectator i μ (rot (ladder (num i μ))) = _
    rw [spectator_rot_ladder]
    have he : (h⁻¹:ℝ) • P h i (e μ) = P 1 i (e μ) := by
      rw [← Complex.coe_smul,P,P,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul]
      congr 1
      have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      push_cast
      field_simp
    rw [← he,← Complex.coe_smul,map_smul]
  maps μ v := by
    change (meterP ha ρ h i).act (spectator i μ (rot v)) =
      spectator i μ (rot (oneMeter ha _ v))
    rw [spectator_imag i μ (meter_continuous a _) (meter_bound ha (momentumScale ρ h))
      _ (fun _ => rfl),rotate_quant]
    rfl

theorem meter_obstruction {X : Type} [AddCommGroup X] [Module ℂ X]
    {J : X →ₗ[ℂ] ↥neutral} {U V : Op X} {x : X} (hh : 0 < h)
    (hx : J x = vacuum) (hu : ∀ v, J (U v) = (meterQ ha ρ h i).act (J v))
    (hp : NormalField.Sym J V) : ShearLift.actAt h V U ≠ 1 :=
  no_plateau (meter_continuous a (positionScale ρ h)) (meter_bound ha _)
    (A:=meterQ ha ρ h i) (fun _ => rfl) hx hu hh (J (V x))
    (fun z => (hp x z).symm) (half_pos ha) (fun _ ht => meter_plateau ha (scale_pos ρ hh) ht)
    (meter_atBot ha (scale_pos ρ hh))

#print axioms momentum_pos
#print axioms scale_pair
#print axioms meterQ_data
#print axioms meterP_data
#print axioms meter_obstruction

end ADM.Quantum.Sharp.Free
