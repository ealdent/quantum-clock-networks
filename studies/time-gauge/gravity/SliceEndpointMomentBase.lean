import SliceContinuousAlgebraBase

/-! # Zero weighted variance on the range of a strictly positive reading -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

namespace Moment

private theorem floor_of_pos {g : C(Ω,ℝ)} (hg : ∀ ω, 0 < g ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ω, ε ≤ g ω := by
  by_cases hn : Nonempty Ω
  · obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
    exact ⟨g x,hg x,fun ω => hx (Set.mem_univ ω)⟩
  · exact ⟨1,one_pos,fun ω => False.elim (hn ⟨ω⟩)⟩

/-- Injectivity only uses compactness of the label space and strict pointwise
positivity. It does not assume the readout is faithful. -/
theorem avg_injective {g : C(Ω,ℝ)} (hg : ∀ ω, 0 < g ω) : Function.Injective (D.avg g) := by
  obtain ⟨ε,he,hg'⟩ := floor_of_pos hg
  refine (injective_iff_map_eq_zero (D.avg g)).mpr ?_
  intro x hx
  have hh (ω : Ω) : 0 ≤ (g - ε • (1 : C(Ω,ℝ))) ω := by
    simpa using sub_nonneg.mpr (hg' ω)
  have hp := D.pos _ hh x
  rw [map_sub,map_smul,D.one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,hx,inner_sub_right,inner_zero_right,inner_smul_right_eq_smul,
    Complex.sub_re,Complex.zero_re,Complex.smul_re,smul_eq_mul,
    show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x] at hp
  by_contra hne
  have hpos := mul_pos he (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith only [hp,hpos]

/-- Minimizing over the center gives the ordinary variance as a lower bound. -/
theorem ordinary_le (f : C(Ω,ℝ)) (x y : E) :
    (⟪x,D.defect f f x⟫_ℂ).re ≤ D.variance f 1 x y := by
  rw [D.defect_diag,D.variance_one,Readout.variance,one_mul]
  have hc : D.form f x y = (⟪D.avg f x,y⟫_ℂ).re :=
    congrArg Complex.re ((D.self f).isSymmetric x y).symm
  have hy : D.form 1 y y = ‖y‖^2 := by
    rw [Readout.form,D.one,ContinuousLinearMap.one_apply]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [hc,hy]
  have h := sq_nonneg ‖D.avg f x-y‖
  rw [norm_sub_sq (𝕜:=ℂ)] at h
  change 0 ≤ ‖D.avg f x‖^2 - 2*(⟪D.avg f x,y⟫_ℂ).re + ‖y‖^2 at h
  linarith only [h]

theorem defect_le_zero {f g : C(Ω,ℝ)} (hg : ∀ ω, 0 < g ω)
    {x y : E} (h : D.variance f g x y = 0) :
    (⟪x,D.defect f f x⟫_ℂ).re ≤ 0 := by
  obtain ⟨ε,he,hg'⟩ := floor_of_pos hg
  have hh (ω : Ω) : 0 ≤ (g - ε • (1 : C(Ω,ℝ))) ω := by
    simpa using sub_nonneg.mpr (hg' ω)
  have hp := D.variance_nonneg f _ hh x y
  have heq : D.variance f (g - ε • (1 : C(Ω,ℝ))) x y =
      D.variance f g x y - ε * D.variance f 1 x y := by
    simp only [Readout.variance,sub_mul,smul_mul_assoc,D.form_sub,D.form_smul]
    ring
  rw [heq,h] at hp
  refine (ordinary_le D f x y).trans ?_
  exact nonpos_of_mul_nonpos_right (by linarith only [hp]) he

/-- The center can vary arbitrarily with the vector. Self-adjointness and
injectivity let us test only on the range of another positive reading. -/
theorem sharp_of_variance {f g w : C(Ω,ℝ)}
    (hg : ∀ ω, 0 < g ω) (hw : ∀ ω, 0 < w ω)
    (h : ∀ v : E, ∃ y : E, D.variance f g (D.avg w v) y = 0) : f ∈ D.sharp := by
  apply D.mem_sharp.mpr
  intro p
  apply sub_eq_zero.mp
  change D.defect f p = 0
  apply ContinuousLinearMap.ext
  intro u
  change D.defect f p u = 0
  apply avg_injective D hw
  rw [map_zero]
  let v := D.avg w (D.defect f p u)
  obtain ⟨y,hy⟩ := h v
  have hq := defect_le_zero D hg hy
  have hb := D.defect_inner f p (D.avg w v) u
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖p‖) hq) (sq_nonneg ‖u‖)
  have he : ⟪D.avg w v,D.defect f p u⟫_ℂ = ⟪v,v⟫_ℂ := (D.self w).isSymmetric _ _
  rw [he,show (⟪v,v⟫_ℂ).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) v] at hb
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (sq_eq_zero_iff.mp ((hb.trans hn).antisymm (sq_nonneg _))))

#print axioms avg_injective
#print axioms ordinary_le
#print axioms sharp_of_variance

end Moment
end ADM.Slice.Endpoint
