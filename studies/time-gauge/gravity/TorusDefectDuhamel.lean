import TorusDefectConjugate

/-! # The commutator estimate along finite log-scale motions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift Charge.occupationLaw Charge.omitted Charge.outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Path E) (R : E →L[ℂ] E) (κ r t : ℝ)

theorem exchange (v : ℝ) :
    HasDerivAt (fun y => A.U κ y t * R * A.U κ r y)
      (A.U κ v t * (R * A.generator κ v - A.generator κ v * R) * A.U κ r v) v := by
  have h := ((A.U_reverse_derivative κ v t).mul_const R).mul (A.U_derivative κ r v)
  change HasDerivAt (fun y => A.U κ y t * R * A.U κ r y)
    (-(A.U κ v t * A.generator κ v) * R * A.U κ r v +
      A.U κ v t * R * (A.generator κ v * A.U κ r v)) v at h
  rw [neg_mul,neg_mul,add_comm,← sub_eq_add_neg,← mul_assoc,← sub_mul,
    mul_assoc (A.U κ v t) R,mul_assoc (A.U κ v t) (A.generator κ v),← mul_sub] at h
  exact h

theorem move {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ y x, ‖R (A.H y x) - A.H y (R x)‖ ≤ K * ‖x‖) :
    ‖R * A.U κ r t - A.U κ r t * R‖ ≤ |κ| * K * |t-r| := by
  let g (v : ℝ) := A.U κ v t * R * A.U κ r v
  have hd (v : ℝ) (_ : v ∈ (univ : Set ℝ)) : DifferentiableAt ℝ g v :=
    (exchange A R κ r t v).differentiableAt
  have h (v : ℝ) (_ : v ∈ (univ : Set ℝ)) : ‖deriv g v‖ ≤ |κ| * K := by
    rw [show deriv g v = _ from (exchange A R κ r t v).deriv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) hK) (fun x => ?_)
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,A.U_norm,
      Path.generator_apply,map_smul,← smul_sub,norm_smul,norm_mul,norm_neg,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    have e := hc v (A.U κ r v x)
    rw [A.U_norm] at e
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg κ)
  have e := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le hd h (mem_univ r) (mem_univ t)
  simpa only [g,A.U_self,one_mul,mul_one,Real.norm_eq_abs] using e

#print axioms exchange
#print axioms move

end ADM.Quantum.TorusAtlas.Clip.Defect
