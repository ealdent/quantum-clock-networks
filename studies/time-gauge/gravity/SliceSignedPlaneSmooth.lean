import SliceSignedPlaneBase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Smoothness of the signed square-root family in the uniform norm -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

/-- A continuous square root near the unit inherits finite smoothness.
The inverse function theorem applies to y ↦ y²/2 at y = 1. -/
theorem smooth_from_square {W A : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {x : W} {g : W → A} (hg : ContinuousAt g x) (he : g x = 1)
    (hs : ContDiffAt ℝ 3 (fun y => g y * g y) x) : ContDiffAt ℝ 3 g x := by
  let f := fun y : A => (1/2:ℝ) • (y*y)
  have h₁ : ContDiffAt ℝ 3 f 1 := by unfold f; fun_prop
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ A) : A →L[ℝ] A) (1:A) := by
    have h := hasFDerivAt_id (𝕜:=ℝ) (1:A)
    convert (h.mul h).const_smul (1/2:ℝ) using 1
    ext y
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,id_eq,
      one_smul,ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_apply]
    module
  have h := h₁.hasStrictFDerivAt' hd (by norm_num)
  have hinv : ContDiffAt ℝ 3 (h.localInverse f _ 1) (f 1) := by
    refine (h.toOpenPartialHomeomorph f).contDiffAt_symm
      (f₀':=ContinuousLinearEquiv.refl ℝ A) h.image_mem_toOpenPartialHomeomorph_target ?_ ?_
    · change HasFDerivAt f _ (h.localInverse f _ 1 (f 1))
      rw [h.localInverse_apply_image]
      exact hd
    · change ContDiffAt ℝ 3 f (h.localInverse f _ 1 (f 1))
      rw [h.localInverse_apply_image]
      exact h₁
  have hq : ContDiffAt ℝ 3 (f ∘ g) x := hs.const_smul (1/2:ℝ)
  have hg' : Tendsto g (𝓝 x) (𝓝 (1:A)) := he ▸ hg
  have hinv' : ContDiffAt ℝ 3 (h.localInverse f _ 1) ((f ∘ g) x) := by
    rw [Function.comp_apply,he]
    exact hinv
  apply (hinv'.comp x hq).congr_of_eventuallyEq
  exact (hg'.eventually h.eventually_left_inverse).mono fun _ hy => hy.symm

namespace Plane
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Plane Ω)

theorem Q_zero : p.Q 0 = 1 := by simp [Q]

theorem Q_pos : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ ξ : Ω, 0 < p.Q x ξ := by
  have hc : Continuous (fun y : (ℝ × ℝ) × Ω => p.Q y.1 y.2) := by unfold Q; fun_prop
  have h : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ ξ ∈ (univ : Set Ω), 0 < p.Q x ξ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro ξ _
    exact (hc.continuousAt (x:=(0,ξ))).eventually (lt_mem_nhds (by simp [p.Q_zero]))
  exact h.mono fun _ hx ξ => hx ξ (mem_univ _)

theorem d_zero : p.d 0 = p.r := by ext ξ; simp [p.d_apply,p.Q_zero]

theorem d_contDiffAt : ContDiffAt ℝ 3 p.d 0 := by
  let g : (ℝ × ℝ) → C(Ω,ℝ) := fun x => ⟨fun ξ => Real.sqrt (p.Q x ξ),by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun y : (ℝ × ℝ) × Ω => Real.sqrt (p.Q y.1 y.2))
    unfold Q
    fun_prop
  have he : g 0 = 1 := by ext ξ; simp [g,p.Q_zero]
  have hs : ContDiffAt ℝ 3 (fun x => g x * g x) 0 := by
    have h : ContDiffAt ℝ 3 p.Q 0 := by unfold Q; fun_prop
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [p.Q_pos] with x hx
    ext ξ
    exact Real.mul_self_sqrt (hx ξ).le
  have h := smooth_from_square hg.continuousAt he hs
  exact (contDiffAt_const (c:=p.r)).mul h

theorem d_smooth : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 3 p.d x :=
  p.d_contDiffAt.eventually (by simp)

#print axioms smooth_from_square
#print axioms d_contDiffAt
#print axioms d_smooth
end Plane
end ADM.Slice.Signed
