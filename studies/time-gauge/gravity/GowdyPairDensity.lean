import GowdyPairGram

/-! # Two-dimensional Fourier uniqueness and total coherent kets

The rational frequencies in the second variable share one common
exceptional null set. Continuity then gives every real frequency on
almost every slice. This proves density in all of planar L².
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


private theorem phase_continuous {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (fun p => ∫ x, phase (p*x)*g x) := by
  apply continuous_of_dominated (bound := fun x => ‖g x‖) _ _ hg.norm
  · exact ae_of_all _ fun x => (phase_cont.comp (continuous_id.mul continuous_const)).mul
      continuous_const
  · intro p
    exact (phase_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hg.1
  · exact fun p => ae_of_all _ fun x => by rw [norm_mul,phase_norm,one_mul]

theorem fourier₂_zero {g : ℝ × ℝ → ℂ} (hm : Measurable g)
    (hg : Integrable g (volume.prod volume))
    (hz : ∀ p s : ℝ, (∫ z : ℝ × ℝ, phase (p*z.1) * (phase (s*z.2) * g z)
      ∂volume.prod volume) = 0) :
    ∀ᵐ z ∂volume.prod volume, g z = 0 := by
  have hs (s : ℝ) : ∀ᵐ x ∂volume, (∫ y, phase (s*y) * g (x,y)) = 0 := by
    have hi : Integrable (fun z : ℝ × ℝ => phase (s*z.2) * g z) (volume.prod volume) :=
      hg.bdd_mul (phase_cont.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable
        ⟨1,fun _ => (phase_norm _).le⟩
    refine fourier_zero hi.integral_prod_left (fun p => ?_)
    have h := hz p s
    have hj : Integrable (fun z : ℝ × ℝ => phase (p*z.1)*(phase (s*z.2)*g z))
        (volume.prod volume) :=
      hi.bdd_mul (phase_cont.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable
        ⟨1,fun _ => (phase_norm _).le⟩
    rw [integral_prod _ hj] at h
    simpa only [integral_const_mul] using h
  have hq : ∀ᵐ x ∂volume, ∀ s : ℚ, (∫ y, phase (s*y)*g (x,y)) = 0 :=
    ae_all_iff.mpr (fun s => hs s)
  apply (Measure.ae_prod_iff_ae_ae (p := fun z => g z = 0)
    (measurableSet_eq_fun hm measurable_const)).mpr
  filter_upwards [hq,hg.prod_right_ae] with x hx hi
  refine fourier_zero hi (fun p => ?_)
  exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on p
    (isClosed_eq (phase_continuous hi) continuous_const) hx

structure Label where
  q : ℝ
  p : ℝ
  r : ℝ
  s : ℝ

def coherent (z : Label) := ket₂ (W z.q z.p vacuum) (W z.r z.s vacuum)

theorem vacuum₂_ne : ∀ᵐ z ∂volume.prod volume, vacuum₂ z ≠ 0 := by
  have hf : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, vacuum z.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae vacuum_ne
  have hs : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, vacuum z.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae vacuum_ne
  filter_upwards [ket₂_ae vacuum vacuum,hf,hs] with z hz hx hy
  rw [vacuum₂,hz]
  exact mul_ne_zero hx hy

private theorem coherent_ae (p s : ℝ) :
    ⇑(coherent ⟨0,-p,0,-s⟩) =ᵐ[volume.prod volume]
      fun z => phase (-p*z.1) * (phase (-s*z.2) * vacuum₂ z) := by
  have hf : (fun z : ℝ × ℝ => W 0 (-p) vacuum z.1) =ᵐ[volume.prod volume]
      fun z => action 0 (-p) vacuum z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (W_ae _ _ _)
  have hs : (fun z : ℝ × ℝ => W 0 (-s) vacuum z.2) =ᵐ[volume.prod volume]
      fun z => action 0 (-s) vacuum z.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (W_ae _ _ _)
  filter_upwards [ket₂_ae (W 0 (-p) vacuum) (W 0 (-s) vacuum),ket₂_ae vacuum vacuum,
    hf,hs] with z hz hv hx hy
  simp only [coherent,vacuum₂,hz,hv,hx,hy,action,zero_div,sub_zero]
  ring

theorem coherent_total : Total₂ coherent := by
  rw [total₂_iff]
  let K := Submodule.span ℂ (Set.range coherent)
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have hm : Measurable (fun z => ⟪vacuum₂ z,w z⟫_ℂ) := by
      simp only [RCLike.inner_apply']
      exact (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable vacuum₂).measurable).mul
        (Lp.stronglyMeasurable w).measurable
    have hz (p s : ℝ) : (∫ z : ℝ × ℝ,
        phase (p*z.1)*(phase (s*z.2)*⟪vacuum₂ z,w z⟫_ℂ) ∂volume.prod volume) = 0 := by
      have ht : ⟪coherent ⟨0,-p,0,-s⟩,w⟫_ℂ = 0 :=
        (K.mem_orthogonal w).mp hw _ (Submodule.subset_span ⟨_,rfl⟩)
      rw [← ht,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coherent_ae p s] with z hx
      simp only [hx,RCLike.inner_apply',map_mul]
      have h (t : ℝ) : (starRingEnd ℂ) (phase (-t)) = phase t := by
        change star _ = _
        rw [phase_star,neg_neg]
      simp only [neg_mul,h,mul_assoc]
    have h0 := fourier₂_zero hm (L2.integrable_inner _ _) hz
    change w = 0
    apply Lp.ext
    filter_upwards [h0,vacuum₂_ne,Lp.coeFn_zero ℂ 2 (volume.prod volume :
      Measure (ℝ × ℝ))] with z hz hn he
    rw [he]
    rw [RCLike.inner_apply'] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by simpa using hn)
  change K.topologicalClosure = ⊤
  rw [← K.orthogonal_orthogonal_eq_closure,he]
  simp

theorem ket₂_total : Total₂ (fun z : H × H => ket₂ z.1 z.2) := by
  rw [total₂_iff]
  apply eq_top_iff.mpr
  rw [← total₂_iff.mp coherent_total]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨z,rfl⟩
  exact ⟨(W z.q z.p vacuum,W z.r z.s vacuum),rfl⟩

#print axioms fourier₂_zero
#print axioms coherent_total
#print axioms ket₂_total
end ADM.Gowdy.Weyl
