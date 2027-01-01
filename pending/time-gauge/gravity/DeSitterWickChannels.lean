import DeSitterWickInteraction

/-! # The finite-dimensional coefficient dependence and continuous time integrand -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


open UV (Step)
variable (e : Catalog) (c t : ℝ)

theorem amp_continuous (k : ℝ) : Continuous (Triad.amp c k) := by
  have h : Continuous (eta c) :=
    continuous_iff_continuousAt.mpr fun t => (eta_deriv c t).continuousAt
  have g : Continuous (u c k) :=
    continuous_iff_continuousAt.mpr fun t => (u_deriv c _ t).continuousAt
  have v : Continuous (size c) :=
    continuous_iff_continuousAt.mpr fun t => (size_deriv c t).continuousAt
  have hs (t : ℝ) : size c t ≠ 0 := (size_pos c t).ne'
  unfold Triad.amp
  simp only [Triad.delta,Operator.label,Triad.Q,Triad.P,Step.top,Step.bot,Step.adj,frame,
    comp,rot,shear,modulation]
  fun_prop (disch := exact hs)

theorem signed_continuous (j : Bool) (k : ℝ) :
    Continuous (fun r => signed j (Triad.amp c k r)) := by
  have h := amp_continuous c k
  cases j <;> simp only [signed,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem instant_continuous (g : Triad) :
    Continuous (fun r => instant c r g) := by
  refine continuous_pi fun j => ?_
  exact (((continuous_const.mul (signed_continuous c j.1 (siteK g.a))).mul
    (signed_continuous c j.2.1 (siteK g.b))).mul (signed_continuous c j.2.2 (siteK g.d)))

theorem entry_linear (g : Triad) (q : Bool) (j : Signs) (w : Pattern) (b : ℂ) :
    entry e g q j w b = b • entry e g q j w 1 := by
  cases q <;> simp [entry,oriented]

def legMap (g : Ordered e) (w : Balanced e) :
    (Signs → ℂ) →L[ℂ] ↥(fixed e) :=
  ∑ j : Signs, ∑ q : Bool, (ContinuousLinearMap.proj j).smulRight
    (onFixed e c t ⟨entry e g.val q j w.val 1,entry_fixed e g.val q j w.val w.property 1⟩)

theorem legMap_apply (g : Ordered e) (w : Balanced e) (B : Coeffs e) :
    legMap e c t g w (B g) = localOp e c t B g (test e c t w) := by
  rw [local_test,hit]
  simp only [legMap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,← map_smul,← map_sum]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,monomial]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ =>
    (entry_linear e _ q j _ _).symm

theorem channels (g : Ordered e) (x : core e c t) :
    ∃ L : (Signs → ℂ) →L[ℂ] ↥(fixed e), ∀ B : Coeffs e, localOp e c t B g x = L (B g) := by
  refine core_induction e c t (P := fun x =>
    ∃ L : (Signs → ℂ) →L[ℂ] ↥(fixed e), ∀ B : Coeffs e, localOp e c t B g x = L (B g))
    x ?_ ?_ ?_ ?_
  · intro w
    exact ⟨legMap e c t g w,fun B => (legMap_apply e c t g w B).symm⟩
  · exact ⟨0,fun B => map_zero _⟩
  · rintro a b ⟨L,hL⟩ ⟨M,hM⟩
    exact ⟨L+M,fun B => by rw [map_add,hL,hM]; rfl⟩
  · rintro z a ⟨L,hL⟩
    exact ⟨z • L,fun B => by rw [map_smul,hL]; rfl⟩

#print axioms amp_continuous
#print axioms instant_continuous
#print axioms channels
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
