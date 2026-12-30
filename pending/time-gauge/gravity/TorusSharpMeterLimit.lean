import TorusSharpBridge
import TorusSharpBackground

/-! # Calibration of both tighter detectors on a moving segment -/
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
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

theorem meter_dilate (ha : 0 < a) (k b : ℝ) (i : Fin 5) (L : ℂ →L[ℝ] ℝ) :
    (meterAt ha (k*b) i L).act = ((meterAt ha k i L).dilate b).act := by
  have e : (meterAt ha (k*b) i L).toProbe.op = ((meterAt ha k i L).dilate b).toProbe.op := by
    apply Osgood.Probe.same
    intro z
    change meter a (k*b) (L (z (.inl i))) = meter a k (L (b • z (.inl i)))
    rw [meter_eq ha,meter_eq ha,map_smul,smul_eq_mul,mul_assoc]
  exact ContinuousLinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun e v.val)

theorem meter_read {k : ℝ} {L : ℂ →L[ℝ] ℝ} (ha : 0 < a) {z : Labels}
    {y : ℝ} (hy : |y| ≤ a/4) (he : k * L (z (.inl i)) = y) :
    (meterAt (half_pos ha) k i L).value z = y := by
  have hb : |y| ≤ a/2/2 := by linarith
  change meter _ k _ = y
  rw [meter_eq (half_pos ha),he,saturate,min_eq_right (abs_le.mp hb).2,
    max_eq_right (abs_le.mp hb).1]

theorem meter_qp (q : Segment u a T ε γ) (ha : 0 < a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (i : Fin 5) (ht : |t| ≤ T) :
    (meterAt (half_pos ha) (Real.sqrt 2 / ρ.val) i Complex.reCLM).value (label β ρ γ t) =
      (γ t).2.1.1 i ∧
    (meterAt (half_pos ha) (Real.sqrt 2 * ρ.val) i Complex.imCLM).value (label β ρ γ t) =
      (γ t).2.2.1 i := by
  constructor
  · refine meter_read ha ?_ (Osgood.shearX_canonical β ρ _ _ i)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (γ t).2.1.1 i).trans
      ((norm_fst_le (γ t).2.1).trans ((norm_fst_le (γ t).2).trans (q.small t ht)))
  · refine meter_read ha ?_ (Osgood.shearP_canonical β ρ _ _ i)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (γ t).2.2.1 i).trans
      ((norm_fst_le (γ t).2.2).trans ((norm_snd_le (γ t).2).trans (q.small t ht)))

#print axioms meter_dilate
#print axioms meter_read
#print axioms meter_qp

end ADM.Quantum.Sharp.Free
