import SliceWaveSharpVacuum
import SliceLocalFormBudget

/-! # The compensated bounded clock has unit commutator speed at every epoch. -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

theorem zeroAmp_rate (t : ℝ) : HasDerivAt zeroAmp (zeroAmp t * Complex.I) t := by
  have ht := ((((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp).const_mul
    (1 / (Real.sqrt 2:ℂ))
  simpa only [zeroAmp,phase,Complex.ofReal_one,one_mul,mul_assoc] using ht

section Rate
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def pointer (A : Pair.Op V) (r : ℝ) : Pair.Op V :=
  zeroAmp r • A + conj (zeroAmp r) • A†

def velocity (A : Pair.Op V) (t : ℝ) : Pair.Op V :=
  (zeroAmp t * Complex.I) • A + conj (zeroAmp t * Complex.I) • A†

theorem velocity_self (A : Pair.Op V) (t : ℝ) : IsSelfAdjoint (velocity A t) := by
  change (velocity A t)† = velocity A t
  rw [velocity,map_add,map_smulₛₗ,map_smulₛₗ,adjoint_adjoint,starRingEnd_apply,starRingEnd_apply,
    star_star,add_comm]

theorem pointer_rate (A : Pair.Op V) (t : ℝ) : HasDerivAt (pointer A) (velocity A t) t := by
  have hc : HasDerivAt (fun r => conj (zeroAmp r)) (conj (zeroAmp t * Complex.I)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (zeroAmp_rate t)
  exact ((zeroAmp_rate t).smul_const A).add (hc.smul_const (A†))

theorem rate_comm (A C : Pair.Op V) (r : ℝ)
    (he : ∀ t, pointer A r * pointer A t - pointer A t * pointer A r =
      (Complex.I * (Real.sin (t-r):ℂ)) • C) :
    pointer A r * velocity A r - velocity A r * pointer A r = Complex.I • C := by
  have hd := ((pointer_rate A r).const_mul (pointer A r)).sub ((pointer_rate A r).mul_const (pointer A r))
  have hi := ((((hasDerivAt_id' r).sub_const r).sin.ofReal_comp).const_mul Complex.I).smul_const C
  rw [sub_self,Real.cos_zero,one_mul,Complex.ofReal_one,mul_one] at hi
  exact hd.unique (hi.congr_of_eventuallyEq (Eventually.of_forall he))

theorem rate_fast (A C : Pair.Op V) (r : ℝ)
    (he : ∀ t, pointer A r * pointer A t - pointer A t * pointer A r =
      (Complex.I * (Real.sin (t-r):ℂ)) • C) (hn : ‖C‖ = 1)
    {c : ℝ} (hc : c < 1) : LocalForm.Fast (pointer A) c r := by
  refine ⟨velocity A r,pointer_rate A r,velocity_self A r,?_⟩
  rwa [rate_comm A C r he,norm_smul,Complex.norm_I,hn,one_mul]
end Rate

theorem speed_comm (r : ℝ) :
    meter r * velocity up r - velocity up r * meter r = Complex.I • defect :=
  rate_comm up defect r (meter_comm r)

theorem defect_norm : ‖defect‖ = 1 := by
  have h := defect.le_opNorm ground.val
  rw [defect_ground,Particles.ground_unit,mul_one] at h
  exact le_antisymm defect_bound h

theorem fast {c : ℝ} (hc : c < 1) (r : ℝ) : LocalForm.Fast meter c r :=
  rate_fast up defect r (meter_comm r) defect_norm hc

theorem ground_response (r t : ℝ) :
    ⟪meter r ground.val,meter t ground.val⟫_ℂ - ⟪meter t ground.val,meter r ground.val⟫_ℂ =
      Complex.I * (Real.sin (t-r):ℂ) := by
  rw [meter_form,defect_ground,inner_self_eq_norm_sq_to_K,Particles.ground_unit]
  simp

#print axioms speed_comm
#print axioms fast
#print axioms ground_response
end Bounded
end ADM.Slice.WaveSharp
