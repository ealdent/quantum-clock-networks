import TorusSignalPanel

/-! # Pointwise response and a single three-slot majorant for all Planck scales -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Panel
open LatticeCharge (Site)
variable {g : Fin 5} {j : Site} {F : ℝ → Labels → ℝ} {H : E → ℝ} {K : Set E}
  {d X P Q₀ Q₁ P₀ P₁ : E} (p : Panel g j F H K d X P Q₀ Q₁ P₀ P₁)
include p

theorem mean {u : ℝ} (hu : 0 < u) (z : Labels) :
    ∃ x ∈ K, ‖x-p.y u z‖ ≤ ‖p.h u z‖ + ‖p.w u z‖ ∧
      stencil g j F u z = third H x (p.w u z) (p.w u z) (p.h u z) / (2*u^3) := by
  obtain ⟨s,t,hs,ht,hf⟩ := stagger_mean (H:=H) (p.y u z) (p.h u z) (p.w u z)
    (fun i k hi hk => p.smooth _ (p.rectangle u hu z i k hi hk))
  refine ⟨_,p.rectangle u hu z s t hs ht,?_,?_⟩
  · rw [add_assoc,add_sub_cancel_left]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  rw [stencil,show stagger (fun a b => F u (change g j a b z)) =
    stagger (fun a b => H (p.y u z + a • p.h u z + b • p.w u z)) by
      dsimp only [stagger]
      rw [p.eval u hu z 1 1 (by simp) (by simp),p.eval u hu z 1 (-1) (by simp) (by simp),
        p.eval u hu z 1 0 (by simp) (by simp),p.eval u hu z (-1) 1 (by simp) (by simp),
        p.eval u hu z (-1) (-1) (by simp) (by simp),p.eval u hu z (-1) 0 (by simp) (by simp)],hf]
  ring

theorem bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, 0 < u → ∀ z, |stencil g j F u z| ≤
      B * ‖shear g z‖ * (‖plus j z‖ + ‖minus j z‖)^2 := by
  have hc : ContinuousOn (iteratedFDeriv ℝ 3 H) K := by
    intro x hx
    obtain ⟨U,hU,hxU,hF⟩ := (p.smooth x hx).contDiffOn' (m:=3) le_rfl (by norm_num)
    simp only [insert_eq_of_mem (mem_univ _),univ_inter] at hF
    have hc := hF.continuousOn_iteratedFDerivWithin (m:=3) le_rfl hU.uniqueDiffOn
    have he : ContinuousOn (iteratedFDeriv ℝ 3 H) U := by
      refine hc.congr (fun y hy => ?_)
      exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (hF.contDiffAt (hU.mem_nhds hy)) hy).symm
    exact (he.continuousAt (hU.mem_nhds hxU)).continuousWithinAt
  obtain ⟨M,hM⟩ := p.compact.exists_bound_of_continuousOn hc
  have hm := (norm_nonneg (iteratedFDeriv ℝ 3 H d)).trans (hM d p.center)
  have hp := p.pos
  refine ⟨M * p.C^3 / 2,by positivity,?_⟩
  intro u hu z
  obtain ⟨x,hx,_,he⟩ := p.mean hu z
  have h₁ := ContinuousMultilinearMap.le_of_opNorm_le (hM x hx) ![p.w u z,p.w u z,p.h u z]
  have he' : iteratedFDeriv ℝ 3 H x ![p.w u z,p.w u z,p.h u z] =
      third H x (p.w u z) (p.w u z) (p.h u z) := by
    rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_two_apply]
    rfl
  rw [he',Fin.prod_univ_three] at h₁
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_self_le_mul_self (norm_nonneg _) (p.small_w u hu z))
      (p.small_h u hu z) (norm_nonneg _) (by positivity)) hm)
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*u^3),div_le_iff₀ (by positivity)]
  rw [← Real.norm_eq_abs]
  exact h₃.trans_eq (by ring)

private theorem point_limit {z : Labels} {x : ℝ → E}
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ‖x u - p.y u z‖ ≤ ‖p.h u z‖ + ‖p.w u z‖) :
    Tendsto x (𝓝[>] (0:ℝ)) (𝓝 d) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha := ((hu.smul_const (hom g X P z)).norm.add
    (hu.smul_const (wave j Q₀ Q₁ P₀ P₁ z)).norm)
  rw [zero_smul,zero_smul,norm_zero,add_zero] at ha
  have hsub : Tendsto (fun u => x u - p.y u z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
      (fun _ => norm_nonneg _)) ?_ ha)
    filter_upwards [h,p.exact_h z,p.exact_w z] with u hu' hh hw
    rwa [hh,hw] at hu'
  simpa only [sub_add_cancel,zero_add] using hsub.add (p.remainder z)

theorem limit (z : Labels) :
    Tendsto (fun u => stencil g j F u z) (𝓝[>] (0:ℝ))
      (𝓝 (third H d (wave j Q₀ Q₁ P₀ P₁ z) (wave j Q₀ Q₁ P₀ P₁ z) (hom g X P z) / 2)) := by
  choose! x _ hx he using fun u (hu : 0 < u) => p.mean hu z
  have hl : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 d) :=
    p.point_limit (z:=z) (eventually_mem_nhdsWithin.mono hx)
  have hc : ContinuousAt (fun y => third H y (wave j Q₀ Q₁ P₀ P₁ z) (wave j Q₀ Q₁ P₀ P₁ z)
      (hom g X P z) / 2) d := (((third_cont (p.smooth d p.center)).clm_apply
        continuousAt_const).clm_apply continuousAt_const).clm_apply continuousAt_const
          |>.div_const _
  refine (hc.tendsto.comp hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin,p.exact_h z,p.exact_w z] with u hu ha hb
  change (0:ℝ) < u at hu
  dsimp only [Function.comp_apply]
  rw [he u hu,ha,hb]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp

#print axioms mean
#print axioms bound
#print axioms limit

end Panel
end ADM.Quantum.AntiWick.Infinite.Signal
