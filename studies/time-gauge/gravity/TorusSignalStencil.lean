import TorusAntiWickBase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A third-order centered difference extracting the wave response to one shear -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def third (H : E → ℝ) := fderiv ℝ (fderiv ℝ (fderiv ℝ H))

def stagger (F : ℝ → ℝ → ℝ) :=
  (F 1 1 + F 1 (-1) - 2*F 1 0) - (F (-1) 1 + F (-1) (-1) - 2*F (-1) 0)

def band (a : ℝ) := |a| ≤ 1

theorem third_cont {H : E → ℝ} {x : E} (hx : ContDiffAt ℝ 3 H x) :
    ContinuousAt (third H) x :=
  ((hx.fderiv_right (m:=2) le_rfl).fderiv_right (m:=1) le_rfl).fderiv_right
    (m:=0) (by norm_num) |>.continuousAt

private theorem line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (y v : E) (s : ℝ) (hd : DifferentiableAt ℝ g (y + s • v)) :
    HasDerivAt (fun t : ℝ => g (y + t • v)) (fderiv ℝ g (y+s • v) v) s := by
  have he : HasDerivAt (fun t : ℝ => y + t • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add y
  exact hd.hasFDerivAt.comp_hasDerivAt _ he

private theorem scalar {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F →L[ℝ] G}
    {f' : F →L[ℝ] G} {s : ℝ} (h : HasDerivAt f f' s) (v : F) :
    HasDerivAt (fun t => f t v) (f' v) s := by
  simpa using h.clm_apply (hasDerivAt_const s v)

private theorem mv {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, g t = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope _ _ hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))

theorem stagger_mean {H : E → ℝ} (y h w : E)
    (hs : ∀ s t, band s → band t → ContDiffAt ℝ 3 H (y + s • h + t • w)) :
    ∃ s t, band s ∧ band t ∧
      stagger (fun u v => H (y + u • h + v • w)) = 2 * third H (y+s • h+t • w) w w h := by
  let F := fun u v : ℝ => H (y + u • h + v • w)
  let D := fun u v : ℝ => fderiv ℝ H (y + u • h + v • w) h
  have hp : band 1 := by simp [band]
  have hn : band (-1) := by simp [band]
  have hz : band 0 := by simp [band]
  have h₁ (s t : ℝ) (hu : band s) (ht : band t) :
      HasDerivAt (fun r => F r t) (D s t) s := by
    have he : HasDerivAt (fun r : ℝ => y + r • h + t • w) h s := by
      simpa using (((hasDerivAt_id' s).smul_const h).const_add y).add_const (t • w)
    exact ((hs s t hu ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ he
  have h₂ (s : ℝ) (hu : s ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun r => F r 1 + F r (-1) - 2 * F r 0)
        (D s 1 + D s (-1) - 2 * D s 0) s :=
    ((h₁ s 1 (abs_le.mpr hu) hp).add (h₁ s (-1) (abs_le.mpr hu) hn)).sub
      ((h₁ s 0 (abs_le.mpr hu) hz).const_mul _)
  obtain ⟨s,hs',hs0⟩ := mv (by norm_num : (-1:ℝ) < 1) h₂
  have hu : band s := abs_le.mpr (Ioo_subset_Icc_self hs')
  let z := y + s • h
  let J := fun t : ℝ => fderiv ℝ (fderiv ℝ H) (z + t • w) w h
  have h₃ (t : ℝ) (ht : band t) : HasDerivAt (D s) (J t) t := by
    exact scalar (line z w t (((hs s t hu ht).fderiv_right (m:=2) le_rfl).differentiableAt
      (by norm_num))) h
  have h₄ (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 0) :
      HasDerivAt (fun t => D s (t+1) - D s t) (J (v+1) - J v) v := by
    have hv' : band (v+1) := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hv'' : band v := abs_le.mpr ⟨hv.1,by linarith [hv.2]⟩
    simpa using ((h₃ (v+1) hv').comp v ((hasDerivAt_id' v).add_const 1)).sub (h₃ v hv'')
  obtain ⟨v,hv,hv0⟩ := mv (by norm_num : (-1:ℝ)<0) h₄
  have h₅ (t : ℝ) (ht : t ∈ Icc v (v+1)) :
      HasDerivAt J (third H (z+t • w) w w h) t := by
    have hb : band t := abs_le.mpr ⟨by linarith [hv.1,ht.1],by linarith [hv.2,ht.2]⟩
    exact scalar (scalar (line z w t ((((hs s t hu hb).fderiv_right (m:=2) le_rfl).fderiv_right
      (m:=1) le_rfl).differentiableAt le_rfl)) w) h
  obtain ⟨t,ht,ht0⟩ := mv (show v < v+1 by linarith) h₅
  refine ⟨s,t,hu,abs_le.mpr ⟨by linarith [hv.1,ht.1],by linarith [hv.2,ht.2]⟩,?_⟩
  change stagger F = 2 * third H (z+t • w) w w h
  unfold stagger
  norm_num at hs0 hv0 ht0
  linarith

#print axioms stagger_mean

end ADM.Quantum.AntiWick.Infinite.Signal
