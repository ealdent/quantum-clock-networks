import GowdyArealHilbertHistory
import GowdyArealFourier
import GowdyArealNested

/-! # Calibrate the mean velocity coherently over arbitrary superpositions of scales -/
noncomputable section
namespace ADM.Gowdy.ArealReadout
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealNested
open ArealMass (M)
open Physical (fixed)
open Real
open scoped InnerProductSpace ENNReal
variable (e : Sign)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A preparation with the same extra velocity at every log scale. -/
def kick (B l : ℝ) := e.val * B * M (exp l)

theorem kick_cont (B : ℝ) : Continuous (kick e B) := by unfold kick M; fun_prop

theorem compensate (B l a b : ℝ) : shear e l a b * kick e B l = (b-a)*B := by
  have hp := (mass_pos l).ne'
  unfold shear kick
  field_simp
  nlinarith [congrArg (fun r : ℝ => (b-a)*B*r) e.property]

theorem strong (B : ℝ) (x : Kin E) :
    Continuous (fun l => shift (kick e B l) x) := by
  have hc := (shift_joint (E := E)).comp ((kick_cont e B).prodMk (continuous_const (y := x)))
  exact hc

def boost (B : ℝ) : Op (Kin (Kin E)) :=
  ArealSum.act (fun l => shift (kick e B l)) (strong e B)

theorem boost_ae (B : ℝ) (x : Kin (Kin E)) :
    ⇑(boost e B x) =ᵐ[volume] fun l => shift (kick e B l) (x l) :=
  ArealSum.act_ae _ (strong e B) x

variable [CompleteSpace E]

def position : Op (Kin (Kin E)) := lift ArealFourier.fourier.symm

theorem position_ae (x : Kin (Kin E)) :
    ⇑(position x) =ᵐ[volume] fun l => ArealFourier.fourier.symm (x l) :=
  lift_ae ArealFourier.fourier.symm x

theorem translate (t u : ℝ) (V : Op E) (x : Kin E) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      ‖ArealFourier.fourier.symm (ArealHilbert.pair V t (shift u x)) q‖ =
        ‖ArealFourier.fourier.symm (ArealHilbert.pair V t x) (q - t*u)‖ := by
  have h : ArealFourier.fourier.symm (ArealHilbert.pair V t x) =
      lift V (ArealFourier.fourier.symm (U t x)) := by
    change ArealFourier.fourier.symm (U t (lift V x)) = _
    rw [U_lift,ArealFourier.inverse_lift]
  have hi := (measurePreserving_sub_right volume (t*u)).quasiMeasurePreserving.ae
    (lift_ae V (ArealFourier.fourier.symm (U t x)))
  filter_upwards [ArealFourier.inverse_boost_ae t u V x,hi] with q hq hv
  rw [h,hv,LinearIsometryEquiv.norm_map]
  exact hq

#print axioms kick_cont
#print axioms compensate
#print axioms strong
#print axioms boost_ae
#print axioms position_ae
#print axioms translate

end ADM.Gowdy.ArealReadout
