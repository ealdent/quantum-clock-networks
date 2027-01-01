import DeSitterBurstSynthesis

/-! # Isometry factor, covariance and the weak reconstruction rule -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst

open scoped ComplexConjugate

variable (e : Catalog) (c t : ℝ) (B : Ordered e → ℂ)

theorem weak_sum (h : Summable (fun g => ‖B g‖^2)) (x : fixed e) :
    HasSum (fun g : Ordered e => B g *
      (⟪x,g.val.excited e c t⟫_ℂ - ⟪x,g.val.opposite e c t⟫_ℂ))
      ⟪x,synth e c t B⟫_ℂ := by
  have hs := (hasSum e c t B h).mapL (innerSL ℂ x)
  change HasSum (fun g => ⟪x,term e c t B g⟫_ℂ) ⟪x,synth e c t B⟫_ℂ at hs
  simpa only [term,inner_smul_right,inner_sub_right] using hs

theorem pair_sum (A : Ordered e → ℂ) (h : Summable (fun g => ‖B g‖^2))
    (ha : Summable (fun g => ‖A g‖^2)) :
    HasSum (fun g => 2 * (conj (A g) * B g)) ⟪synth e c t A,synth e c t B⟫_ℂ := by
  apply (weak_sum e c t B h (synth e c t A)).congr_fun
  intro g
  rw [← inner_conj_symm _ (g.val.excited e c t),← inner_conj_symm _ (g.val.opposite e c t),
    coefficient e c t A ha,opposite_coefficient e c t A ha,map_neg]
  ring

theorem norm_sq (h : Summable (fun g => ‖B g‖^2)) :
    ‖synth e c t B‖^2 = 2 * ∑' g, ‖B g‖^2 := by
  have hs := (pair_sum e c t B B h h).tsum_eq.symm
  rw [inner_self_eq_norm_sq_to_K,tsum_mul_left] at hs
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.conj_mul'] at hs
  exact hs

theorem injective {A : Ordered e → ℂ} (h : Summable (fun g => ‖B g‖^2))
    (ha : Summable (fun g => ‖A g‖^2)) :
    synth e c t B = synth e c t A ↔ B = A := by
  refine ⟨fun he => ?_,congrArg (synth e c t)⟩
  funext g
  rw [← coefficient e c t B h g,← coefficient e c t A ha g,he]

section transport
variable (s : ℝ)

theorem opposite_evolves (g : Triad) :
    evolution e c s t (g.opposite e c s) = g.opposite e c t := by
  rw [evolution,Product.between,LinearIsometryEquiv.trans_apply,Triad.opposite,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem term_evolves (e : Catalog) (c s t : ℝ) (B : Ordered e → ℂ) (g : Ordered e) :
    evolution e c s t (term e c s B g) = term e c t B g := by
  rw [term,term,map_smul,map_sub,Triad.evolves,opposite_evolves]

theorem evolves (e : Catalog) (c s t : ℝ) (B : Ordered e → ℂ)
    (h : Summable (fun g => ‖B g‖^2)) :
    evolution e c s t (synth e c s B) = synth e c t B := by
  have hs := (hasSum e c s B h).mapL
    (evolution e c s t).toContinuousLinearEquiv.toContinuousLinearMap
  change HasSum (fun g => evolution e c s t (term e c s B g))
    (evolution e c s t (synth e c s B)) at hs
  exact (hs.congr_fun (fun g => (term_evolves e c s t B g).symm)).unique (hasSum e c t B h)

theorem continuous (h : Summable (fun g => ‖B g‖^2)) :
    Continuous (fun u => synth e c u B) := by
  have he : (fun u => synth e c u B) = (fun u => evolution e c 0 u (synth e c 0 B)) :=
    funext fun u => (evolves e c 0 u B h).symm
  rw [he]
  have hg : Continuous (fun u : ℝ => ((0:ℝ),u,synth e c 0 B)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have ha := (Torus.continuity e c).comp hg
  simpa only [Function.comp_def] using ha

end transport
#print axioms weak_sum
#print axioms pair_sum
#print axioms norm_sq
#print axioms injective
#print axioms evolves
#print axioms continuous

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
