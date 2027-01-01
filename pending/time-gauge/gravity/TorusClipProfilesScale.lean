import TorusClipProject

/-! # Reduction of derivative bounds to a compact set by local affine contractions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Filter Set
open LatticeCharge (Site idx)
open TorusModuli (Input)
open LatticeAtlas (envelope envelope_pos)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The local affine contraction moves the base point into a bounded ball.
The translation term permits unmodified coordinates such as time. -/
def ProfileReduction (f : E → E) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ x : E, ∃ (L : E →L[ℝ] E) (c : E), ‖L‖ ≤ 1 ∧ ‖L x + c‖ ≤ R ∧
    ∀ᶠ y in 𝓝 x, f (L y + c) = f y + c

namespace ProfileReduction

private theorem derivative_scale {f : E → E} (hf : ContDiff ℝ 2 f) (x : E)
    (L : E →L[ℝ] E) (c : E) (hl : ‖L‖ ≤ 1)
    (he : ∀ᶠ y in 𝓝 x, f (L y + c) = f y + c) :
    ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f (L x + c)‖ ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (L x + c)‖ := by
  let P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E E E).flip L
  have hp : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun D => ?_
    rw [one_mul]
    exact (D.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg _) hl)
  have hd := hf.differentiable (by norm_num)
  have hL (y : E) : HasFDerivAt (fun v : E => L v + c) L y := L.hasFDerivAt.add_const c
  have he' : (f ∘ fun y => L y + c) =ᶠ[𝓝 x] (fun y => f y + c) := he
  have hD : fderiv ℝ f =ᶠ[𝓝 x] (P ∘ fderiv ℝ f ∘ fun y => L y + c) := by
    filter_upwards [he'.fderiv (𝕜 := ℝ)] with y hy
    rw [((hd y).hasFDerivAt.add_const c).fderiv,
      (((hd (L y + c)).hasFDerivAt).comp y (hL y)).fderiv] at hy
    exact hy.symm
  constructor
  · rw [hD.eq_of_nhds]
    simpa only [one_mul] using P.le_of_opNorm_le hp (fderiv ℝ f (L x + c))
  · have h2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
    have d := P.hasFDerivAt.comp x ((h2 (L x + c)).hasFDerivAt.comp x (hL x))
    rw [hD.fderiv_eq,d.fderiv]
    exact (P.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
      (((fderiv ℝ (fderiv ℝ f) (L x+c)).opNorm_comp_le L).trans
        (mul_le_of_le_one_right (norm_nonneg _) hl)))

theorem bounded [ProperSpace E] {f : E → E} (h : ProfileReduction f) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  obtain ⟨R,_,hR⟩ := h
  have K := isCompact_closedBall (0 : E) R
  obtain ⟨C,hC⟩ := K.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨D,hD⟩ := K.exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl).continuousOn
  refine ⟨max C D,fun x => ?_⟩
  obtain ⟨L,c,hl,hx,he⟩ := hR x
  have hm : L x + c ∈ Metric.closedBall (0 : E) R := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨h₁,h₂⟩ := derivative_scale hf x L c hl he
  exact ⟨h₁.trans ((hC _ hm).trans (le_max_left _ _)),
    h₂.trans ((hD _ hm).trans (le_max_right _ _))⟩

#print axioms bounded

end ProfileReduction

end ADM.Quantum.TorusAtlas.Clip
