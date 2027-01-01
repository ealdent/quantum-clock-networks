import TorusSharpBridgeFiber

/-! # A state-independent finite decoder close in norm to a bounded physical meter -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Real
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}


theorem bridge_Q (ha : 0 < a) (ρ : TorusQuantum.Width) (hh : 0 < h) (i : Fin 5) :
    ‖sensorQ ha ρ hh i (resolution a (positionScale ρ h)) -
      (meterQ (half_pos ha) ρ h i).act‖ ≤ 2*positionScale ρ h :=
  (readingQ ha ρ h i).bridge (scale_pos ρ hh) (readingQ (half_pos ha) ρ h i) rfl

theorem bridge_P (ha : 0 < a) (ρ : TorusQuantum.Width) (hh : 0 < h) (i : Fin 5) :
    ‖sensorP ha ρ hh i (resolution a (momentumScale ρ h)) -
      (meterP (half_pos ha) ρ h i).act‖ ≤ 2*momentumScale ρ h :=
  (readingP ha ρ h i hh).bridge (momentum_pos ρ hh)
    (readingP (half_pos ha) ρ h i hh) rfl

theorem bridge_real (ha : 0 < a) (hk : 0 < k) (i : Fin 5) :
    ‖sensor ha hk (meterAt ha k i Complex.reCLM) (resolution a k) -
      (meterAt (half_pos ha) k i Complex.reCLM).act‖ ≤ 2*k := by
  let ρ : TorusQuantum.Width := ⟨Real.sqrt 2 / k,by positivity⟩
  have he : positionScale ρ 1 = k := by
    simp only [positionScale,ρ,Real.sqrt_one]
    field_simp
  simpa only [sensorQ,meterQ,he] using bridge_Q ha ρ zero_lt_one i

theorem bridge_imag (ha : 0 < a) (hk : 0 < k) (i : Fin 5) :
    ‖sensor ha hk (meterAt ha k i Complex.imCLM) (resolution a k) -
      (meterAt (half_pos ha) k i Complex.imCLM).act‖ ≤ 2*k := by
  let ρ : TorusQuantum.Width := ⟨k / Real.sqrt 2,by positivity⟩
  have he : momentumScale ρ 1 = k := by
    simp only [momentumScale,ρ,Real.sqrt_one]
    field_simp
  simpa only [sensorP,meterP,he] using bridge_P ha ρ zero_lt_one i

#print axioms bridge_Q
#print axioms bridge_P
#print axioms bridge_real
#print axioms bridge_imag
end ADM.Quantum.Sharp.Free
