import TorusOsgoodJet

/-! # Chain rule with a compact target and unrestricted source -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 600000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {a b d : ℝ} {K : Set E}


theorem JetCap.chain {L : Set F} (hg : JetCap L g b 1) (hf : JetCap univ f a d)
    (hi : ∀ x, f x ∈ L) : JetCap univ (g ∘ f) (b*a+b*a*a) d := by
  have hd := hf.scale
  have ha := hf.nonneg
  have hb := hg.nonneg
  have hf' (x : E) := hf.diff (mem_univ x)
  have hg' (x : E) := hg.diff (hi x)
  have h1 : fderiv ℝ (g ∘ f) =
      fun x => (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
    funext fun x => fderiv_comp x (hg' x) (hf' x)
  refine ⟨by positivity,hd,fun x _ => (hg.smooth _ (hi x)).comp x
    (hf.smooth _ (mem_univ x)),fun x _ => ?_,fun x _ => ?_⟩
  · rw [h1]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hg.first _ (hi x)) (hf.first x (mem_univ _))
        (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_one,add_mul,mul_assoc b]
    exact le_add_of_nonneg_right (by positivity)
  · rw [h1]
    have hk := hg.diff₂ (hi x)
    have hm := hf.diff₂ (mem_univ x)
    have hq : fderiv ℝ (fun x => (fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x =
        ((ContinuousLinearMap.compL ℝ E F G) (fderiv ℝ g (f x))).comp
          (fderiv ℝ (fderiv ℝ f) x) +
        ((ContinuousLinearMap.compL ℝ E F G).flip (fderiv ℝ f x)).comp
          (fderiv ℝ ((fderiv ℝ g) ∘ f) x) :=
      fderiv_clm_comp (hk.comp x (hf' x)) hm
    rw [hq,fderiv_comp _ hk (hf' x)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖(fderiv ℝ g (f x)).comp (fderiv ℝ (fderiv ℝ f) x v) +
      (fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x v)).comp (fderiv ℝ f x)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have hg₁ := hg.first _ (hi x)
    have hg₂ := hg.second _ (hi x)
    have hf₁ := hf.first x (mem_univ _)
    have hf₂ := hf.second x (mem_univ _)
    have hm₁ := (fderiv ℝ f x).le_of_opNorm_le hf₁ v
    have hm₂ := (fderiv ℝ (fderiv ℝ f) x).le_of_opNorm_le hf₂ v
    have hbg := ((fderiv ℝ (fderiv ℝ g) (f x)).le_of_opNorm_le hg₂ (fderiv ℝ f x v)).trans
      (mul_le_mul_of_nonneg_left hm₁ (by positivity))
    refine (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hg₁ hm₂ (norm_nonneg _) (by positivity)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hbg hf₁ (norm_nonneg _) (by positivity)))).trans (le_of_eq ?_)
    ring

theorem JetCap.comp (hg : JetCap univ g b 1) (hf : JetCap univ f a d) :
    JetCap univ (g ∘ f) (b*a+b*a*a) d := hg.chain hf (fun _ => mem_univ _)

#print axioms JetCap.chain
end ADM.Quantum.Osgood
