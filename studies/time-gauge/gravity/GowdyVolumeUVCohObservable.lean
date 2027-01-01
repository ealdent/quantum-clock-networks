import GowdyVolumeUVCohSpin

/-! # Exact realization of the area statistic by bounded tests -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


theorem norm_mean (X : State) :
    ⟪X,normalization.bounded X⟫_ℂ = (mass X:ℂ) := by
  rw [Test.average,mass,← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  change ⟪X k,((weight k * k:ℝ):ℂ) • X k⟫_ℂ = _
  dsimp only
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem detector_mean (n : ℕ) (X : State) :
    ((n:ℂ)+1)*⟪X,(detector n).bounded X⟫_ℂ = (output n X:ℂ) := by
  rw [Test.average,output,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  change ((n:ℂ)+1)*⟪X k,(weight k:ℂ) • spin n (X k)⟫_ℂ = _
  dsimp only
  rw [inner_smul_right,spin_mean,modeValue]
  simp [Complex.mul_im]
  ring

theorem read_eq (n : ℕ) (X : State) :
    read n X = ((n:ℝ)+1)*(⟪X,(detector n).bounded X⟫_ℂ).re /
      (⟪X,normalization.bounded X⟫_ℂ).re := by
  have h := congrArg Complex.re (detector_mean n X)
  simp [Complex.mul_re] at h
  rw [norm_mean,Complex.ofReal_re,h,read]

#print axioms norm_mean
#print axioms detector_mean
#print axioms read_eq

end ADM.Gowdy.VolumeUV.Coherence
