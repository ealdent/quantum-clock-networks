import GowdyVolumeFlowFlux
import GowdyVolumeProp
import GowdyVolumeShift

/-! # Cumulative probability cannot increase for any comoving state -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

theorem fourier_rate (ht : HasDerivAt f ((-Complex.I) • (Lift P (f t) + Lift C z)) t) :
    HasDerivAt (fun b => ArealFourier.fourier (f b)) ((-Complex.I) •
      (Lift P (ArealFourier.fourier (f t)) + Lift C (ArealFourier.fourier z))) t := by
  rw [lift_fourier,lift_fourier,← map_add,← map_smul]
  exact compose ArealFourier.fourier.toContinuousLinearEquiv.toContinuousLinearMap ht

theorem antitone_domain (a c : ℝ) (hz : ∀ᵐ k : ℝ ∂volume, (k:ℂ) • z k = x k) :
    Antitone (fun b => ‖left c (ArealFourier.fourier ((dynamics A).U a b x))‖^2) := by
  have ht (b : ℝ) : HasDerivAt (fun t => (dynamics A).U a t x) ((-Complex.I) •
      (Lift (A.P b) ((dynamics A).U a b x) + Lift (A.C b) ((dynamics A).U a b z))) b :=
    dynamics_derivative A a b hz
  apply antitone_of_deriv_nonpos
  · intro b
    exact (mass_rate (fourier_rate (ht b)) c).differentiableAt
  · intro b
    exact nonpositive (A.P_sa b) (A.C_sa b) (A.C_pos b) (fourier_rate (ht b))
      (VolumeShift.derivative (domain_preserved A a b hz)) c

theorem antitone_all (a c : ℝ) (x : Kin E) :
    Antitone (fun b => ‖left c (ArealFourier.fourier ((dynamics A).U a b x))‖^2) := by
  intro s t h
  have hl (b : ℝ) : Tendsto (fun n =>
      ‖left c (ArealFourier.fourier ((dynamics A).U a b (VolumeShift.cutoff n x)))‖^2)
        atTop (𝓝 (‖left c (ArealFourier.fourier ((dynamics A).U a b x))‖^2)) :=
    ((((left c).continuous.comp (ArealFourier.fourier.continuous.comp
      ((dynamics A).U a b).continuous)).norm.pow 2).tendsto x).comp (VolumeShift.cutoff_tendsto x)
  apply le_of_tendsto_of_tendsto (hl t) (hl s)
  exact Eventually.of_forall fun n =>
    (VolumeShift.cutoff_divide n x).elim fun _ hz => antitone_domain A a c hz h

#print axioms fourier_rate
#print axioms antitone_domain
#print axioms antitone_all

end ADM.Gowdy.VolumeFlow
