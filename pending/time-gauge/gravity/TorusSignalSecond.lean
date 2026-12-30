import TorusSignalStencil

/-! # Recover a genuine third derivative from the measured quadratic force -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

theorem second_of_limit {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g b 0)
    (hl : Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 a)) : b = 2*a := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h0 : f 0 = 0 := by
    refine tendsto_nhds_unique (hd.self_of_nhds.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))) ?_
    have h := hl.mul (ht.pow 2)
    rw [show a * 0^2 = 0 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    exact div_mul_cancel₀ _ (pow_ne_zero _ (show t ≠ 0 from h))
  have h1 : g 0 = 0 := by
    have h := hl.mul ht
    rw [mul_zero] at h
    refine tendsto_nhds_unique hd.self_of_nhds.tendsto_slope_zero (h.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t h
    change t ≠ 0 at h
    simp only [zero_add,h0,sub_zero,smul_eq_mul]
    field_simp
  have hb := hg.tendsto_slope_zero.div_const 2
  simp only [zero_add,h1,sub_zero,smul_eq_mul] at hb
  have hw : Tendsto (fun t => f t / t^2) (𝓝[>] 0) (𝓝 (b/2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb ε hε
    obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp hd
    refine ⟨min δ r,lt_min hδ hr,?_⟩
    intro t h ht
    change 0 < t at h
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos h] at ht
    have der : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x := by
      intro x hx
      apply hd
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
      exact hx.2.trans_lt (lt_min_iff.mp ht).2
    have d2 (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).pow 2
    obtain ⟨x,hx,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g h
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => der x (Ioo_subset_Icc_self hx)) (fun t => t^2) (fun x => 2*x)
      (fun x _ => (d2 x).continuousAt.continuousWithinAt) (fun x _ => d2 x)
    simp only [h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at e
    have ee : f t / t^2 = x⁻¹ * g x / 2 := by
      have hn := hx.1.ne'
      field_simp
      nlinarith [e]
    rw [ee]
    apply hb (show x ≠ 0 from hx.1.ne')
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hx.1]
    exact hx.2.trans (lt_min_iff.mp ht).1
  linarith [tendsto_nhds_unique hw (hl.mono_left (nhdsGT_le_nhdsNE _))]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem forceLine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (y v : E) (s : ℝ) (hd : DifferentiableAt ℝ g (y + s • v)) :
    HasDerivAt (fun t : ℝ => g (y + t • v)) (fderiv ℝ g (y+s • v) v) s := by
  have he : HasDerivAt (fun t : ℝ => y + t • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add y
  exact hd.hasFDerivAt.comp_hasDerivAt _ he

private theorem forceScalar {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F →L[ℝ] G}
    {f' : F →L[ℝ] G} {s : ℝ} (h : HasDerivAt f f' s) (v : F) :
    HasDerivAt (fun t => f t v) (f' v) s := by
  simpa using h.clm_apply (hasDerivAt_const s v)

theorem third_of_force {F : E → ℝ} {d w h : E} {a : ℝ} (hs : ContDiffAt ℝ 3 F d)
    (hl : Tendsto (fun t : ℝ => fderiv ℝ F (d + t • w) h / t^2) (𝓝[≠] 0) (𝓝 a)) :
    third F d w w h = 2*a := by
  refine second_of_limit (g := fun t => fderiv ℝ (fderiv ℝ F) (d + t • w) w h) ?_ ?_ hl
  · have h0 : Tendsto (fun r : ℝ => d + r • w) (𝓝 0) (𝓝 d) := by
      simpa using (show Continuous (fun r : ℝ => d + r • w) from by fun_prop).tendsto 0
    filter_upwards [h0.eventually (hs.eventually (by norm_num))] with t ht'
    have hD := (ht'.fderiv_right (m := 2) le_rfl).differentiableAt (by norm_num)
    exact forceScalar (forceLine d w t hD) h
  · have hE (t : ℝ) (ht : ContDiffAt ℝ 3 F (d + t • w)) :
        HasDerivAt (fun x => fderiv ℝ (fderiv ℝ F) (d + x • w) w h)
          (third F (d + t • w) w w h) t := by
      exact forceScalar (forceScalar (forceLine d w t ((((ht.fderiv_right
        (m:=2) le_rfl).fderiv_right (m:=1) le_rfl).differentiableAt le_rfl))) w) h
    have hx := hE 0 (by simpa using hs)
    rw [zero_smul,add_zero] at hx
    exact hx

#print axioms second_of_limit
#print axioms third_of_force
end ADM.Quantum.AntiWick.Infinite.Signal
