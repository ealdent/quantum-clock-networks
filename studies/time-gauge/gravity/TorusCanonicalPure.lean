import TorusCanonicalEffects

/-! # Controlling an unknown readout by the probability of a pure state -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

namespace Apparatus
open Pair.Sample (ev IsPOVM)
variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {x y : Fock.Space} {B : Device}

def mean (x : Fock.Space) : Device →ₗ[ℝ] ℝ :=
  (Complex.reCLM.comp (((innerSL ℂ x).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℂ Fock.Space x).restrictScalars ℝ))).toLinearMap

theorem mean_eq (x : Fock.Space) (B : Device) : mean x B = (⟪x,B x⟫_ℂ).re := rfl

theorem mean_one (x : Fock.Space) : mean x 1 = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜:=ℂ) x

theorem mean_le (hb : ‖B‖ ≤ 1) (x : Fock.Space) : |mean x B| ≤ ‖x‖ ^ 2 := by
  rw [mean_eq,sq]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((B.le_of_opNorm_le hb x).trans_eq (one_mul _))
      (norm_nonneg _)))

def rayOp (y : Fock.Space) : Device := (innerSL ℂ y).smulRight y

theorem ray_apply (y x : Fock.Space) : rayOp y x = ⟪y,x⟫_ℂ • y := rfl

theorem ray_cont (x : Fock.Space) : Continuous (fun y => rayOp y x) := by
  simp_rw [ray_apply]
  fun_prop

theorem ray_norm (y : Fock.Space) : ‖rayOp y‖ ≤ ‖y‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro x
  rw [ray_apply,norm_smul]
  exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans_eq (by ring)

theorem mean_ray (y x : Fock.Space) : mean x (rayOp y) = ‖⟪y,x⟫_ℂ‖ ^ 2 := by
  rw [mean_eq,ray_apply,inner_smul_right,← inner_conj_symm x y,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem ray_residual (hy : ‖y‖ = 1) (x : Fock.Space) :
    mean x (1-rayOp y) = ‖x-rayOp y x‖ ^ 2 := by
  rw [map_sub,mean_one,mean_ray,norm_sub_sq (𝕜:=ℂ),
    show RCLike.re ⟪x,rayOp y x⟫_ℂ = mean x (rayOp y) from rfl,mean_ray,ray_apply,norm_smul,hy,mul_one]
  ring

theorem trimmed_mean (y x : Fock.Space) (B : Device) :
    mean (rayOp y x) B = mean x (rayOp y) * mean y B := by
  rw [mean_ray,mean_eq,mean_eq,ray_apply,map_smul,inner_smul_left,
    inner_smul_right,mul_left_comm,← mul_assoc,Complex.mul_conj,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq]

#print axioms mean_eq
#print axioms mean_one
#print axioms mean_le
#print axioms ray_apply
#print axioms ray_cont
#print axioms ray_norm
#print axioms mean_ray
#print axioms ray_residual
#print axioms trimmed_mean

end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical
