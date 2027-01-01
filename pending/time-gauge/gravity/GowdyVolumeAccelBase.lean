import GowdyVolumeProp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Acceleration of the velocity expectation

The reciprocal-scale Hamiltonian P+C/k gives the commutator i[P,C].
A scalar phase makes no contribution. The derivative of C itself
enters separately in the numerator.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mean (C : E →L[ℂ] E) (x : E) : ℝ := (⟪x,C x⟫_ℂ).re

def bracket (P C : E →L[ℂ] E) := Complex.I • (P * C - C * P)

theorem bracket_apply (P C : E →L[ℂ] E) (x : E) :
    bracket P C x = Complex.I • (P (C x) - C (P x)) := by
  rw [bracket,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]

theorem mean_add (A B : E →L[ℂ] E) (x : E) :
    mean (A+B) x = mean A x + mean B x := by
  rw [mean,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  rfl

theorem mean_scale (A : E →L[ℂ] E) (r : ℝ) (x : E) :
    mean (r • A) x = r * mean A x := by
  rw [mean,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul]
  rfl

theorem mean_smul (A : E →L[ℂ] E) (x : E) (c : ℂ) :
    mean A (c • x) = ‖c‖^2 * mean A x := by
  rw [mean,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,mul_comm (conj c) c,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]
  rfl

theorem operator_derivative {A : ℝ → E →L[ℂ] E} {T : E →L[ℂ] E}
    {u : ℝ → E} {v : E} {t : ℝ} (hA : HasDerivAt A T t) (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => A s (u s)) (T (u t) + A t v) t := by
  have hd := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hA
  exact hd.clm_apply hu

variable [CompleteSpace E]

theorem bracket_sa {P C : E →L[ℂ] E} (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C) :
    IsSelfAdjoint (bracket P C) := by
  change star C = C at hC
  change star P = P at hP
  unfold bracket IsSelfAdjoint
  rw [star_smul,star_sub,star_mul,star_mul,hP,hC,Complex.star_def,Complex.conj_I,
    neg_smul,← smul_neg,neg_sub]

theorem force_inner {P C : E →L[ℂ] E} (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C)
    (T : E →L[ℂ] E) (u z : E) (hz : ⟪z,C u⟫_ℂ = ⟪C u,z⟫_ℂ) :
    ⟪u,T u + C ((-Complex.I) • (P u + z))⟫_ℂ + ⟪(-Complex.I) • (P u + z),C u⟫_ℂ =
      ⟪u,(T + bracket P C) u⟫_ℂ := by
  have hp : ⟪P u,C u⟫_ℂ = ⟪u,P (C u)⟫_ℂ := hP.isSymmetric u (C u)
  have hc : ⟪C u,z⟫_ℂ = ⟪u,C z⟫_ℂ := hC.isSymmetric u z
  rw [ContinuousLinearMap.add_apply,bracket_apply,inner_add_right,inner_add_right,
    map_smul,map_add,inner_smul_right,inner_add_right,inner_smul_left,
    inner_add_left,inner_smul_right,inner_sub_right,hp,
    hz,hc,map_neg,Complex.conj_I]
  ring

theorem mean_derivative {A : ℝ → E →L[ℂ] E} {P T : E →L[ℂ] E}
    {u : ℝ → E} {z : E} {t : ℝ} (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint (A t))
    (hA : HasDerivAt A T t)
    (hu : HasDerivAt u ((-Complex.I) • (P (u t) + z)) t)
    (hz : ⟪z,A t (u t)⟫_ℂ = ⟪A t (u t),z⟫_ℂ) :
    HasDerivAt (fun s => mean (A s) (u s)) (mean (T + bracket P (A t)) (u t)) t := by
  have h := hu.inner ℂ (operator_derivative hA hu)
  rw [force_inner hP hC T _ _ hz] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

variable (A : Model E)

def numerator (b : ℝ) := deriv A.C b + bracket (A.P b) (A.C b)

def velocity (k a : ℝ) (x : E) (b : ℝ) : ℝ :=
  3/4 * ‖x‖^2 + mean (A.C b) (U A k a b x) / k^2

theorem velocity_derivative (k a b : ℝ) (x : E) (hc : DifferentiableAt ℝ A.C b) :
    HasDerivAt (velocity A k a x) (mean (numerator A b) (U A k a b x) / k^2) b := by
  have hu := derivative A k a b x
  rw [ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] at hu
  have h := mean_derivative (A.P_sa b) (A.C_sa b) hc.hasDerivAt hu
    (by rw [← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal])
  exact (h.div_const (k^2)).const_add _

theorem velocity_lower (k a b : ℝ) (x : E) :
    3/4 * ‖x‖^2 ≤ velocity A k a x b :=
  le_add_of_nonneg_right (div_nonneg (A.C_pos b _) (sq_nonneg _))


#print axioms mean
#print axioms bracket
#print axioms bracket_apply
#print axioms mean_add
#print axioms mean_scale
#print axioms mean_smul
#print axioms operator_derivative
#print axioms bracket_sa
#print axioms force_inner
#print axioms mean_derivative
#print axioms numerator
#print axioms velocity
#print axioms velocity_derivative
#print axioms velocity_lower
end ADM.Gowdy.VolumeAccel
