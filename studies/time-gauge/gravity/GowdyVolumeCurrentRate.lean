import GowdyVolumeCurrentBase

/-! # Two nonnegative contributions make up the instantaneous volume current -/
noncomputable section
namespace ADM.Gowdy.VolumeCurrent
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {P C : E →L[ℂ] E}

def current (C : E →L[ℂ] E) (R c : ℝ) (x z : Kin E) :=
  3/4 * ‖T R c x‖^2 + (⟪T R c z,C (T R c z)⟫_ℂ).re

theorem local_rate (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C)
    (hz : TimesK z x) (hw : TimesK x w) (hx : Band R x) (hb : Band R z) (c : ℝ) :
    2 * (⟪left c (fourier x),left c ((-Complex.I) •
      (Lift P (fourier x) + Lift C (fourier z)) + (3/4:ℝ) •
        (Complex.I • fourier w))⟫_ℂ).re = -current C R c x z := by
  have h₁ := radiation_boundary hz hb hC c
  have h₂ := drift_boundary hw hx c
  rw [map_add,inner_add_right,Complex.add_re,current_identity hP]
  rw [← Complex.coe_smul (3/4:ℝ),map_smul (left c) (((3/4:ℝ):ℂ)),inner_smul_right,Complex.re_ofReal_mul]
  unfold current
  linarith

variable (A : Model E)

theorem band_preserved (a b : ℝ) (hx : Band R x) : Band R ((history A).U a b x) := by
  change Band R (total A a b x)
  filter_upwards [hx,total_ae A a b x] with k hk h
  intro he
  rw [h,hk he,map_zero,smul_zero]

theorem cumulative_rate (a b : ℝ) (hz : TimesK z x) (hw : TimesK x w)
    (hx : Band R x) (hb : Band R z) (c : ℝ) :
    HasDerivAt (fun t => ‖left c (fourier ((history A).U a t x))‖^2)
      (-current (A.C b) R c ((history A).U a b x) ((history A).U a b z)) b :=
  (mass_rate (position_rate A a b hz hw) c).congr_deriv
    (local_rate (A.P_sa b) (A.C_sa b) (preserved A a b hz) (preserved A a b hw)
      (band_preserved A a b hx) (band_preserved A a b hb) c)

#print axioms current
#print axioms local_rate
#print axioms band_preserved
#print axioms cumulative_rate

end ADM.Gowdy.VolumeCurrent
