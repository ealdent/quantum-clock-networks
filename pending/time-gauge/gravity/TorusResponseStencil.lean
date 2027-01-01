import LatticeChartExpansion

/-! # Extract a mixed Hamiltonian derivative from four third-order radial limits.

The centered difference of two translates has vanishing first and second
terms after subtracting the first derivative. Its third directional derivative
is small by continuity. No estimates on a differentiated radial remainder are used.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000



private theorem mv {f g : ℝ → ℝ} {t M : ℝ} (hf : f 0 = 0)
    (hd : ∀ x, |x| ≤ |t| → HasDerivAt f (g x) x)
    (hb : ∀ x, |x| ≤ |t| → |g x| ≤ M) (x : ℝ) (hx : |x| ≤ |t|) :
    |f x| ≤ M * |t| := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb t le_rfl)
  have he : (0:ℝ) ∈ Icc (-|t|) |t| := abs_le.mp (by rw [abs_zero]; exact abs_nonneg _)
  have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := M)
    (fun y hy => (hd y (abs_le.mpr hy)).differentiableAt)
    (fun y hy => by
      rw [(hd y (abs_le.mpr hy)).deriv,Real.norm_eq_abs]
      exact hb _ (abs_le.mpr hy)) he (show x ∈ Icc (-|t|) |t| from abs_le.mp hx)
  rw [hf,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx hM)

private theorem third_bound (f g j k : ℝ → ℝ → ℝ)
    (hf : ∀ t, f t 0 = 0) (hg : ∀ t, g t 0 = 0) (hj : ∀ t, j t 0 = 0)
    (hd : ∀ᶠ p : ℝ × ℝ in 𝓝 0, HasDerivAt (f p.1) (g p.1 p.2) p.2 ∧
      HasDerivAt (g p.1) (j p.1 p.2) p.2 ∧ HasDerivAt (j p.1) (k p.1 p.2) p.2)
    (hk : Tendsto (fun p : ℝ × ℝ => k p.1 p.2) (𝓝 0) (𝓝 0)) :
    Tendsto (fun t => f t t / t^3) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs := hd.and (Metric.tendsto_nhds.mp hk (ε/2) (half_pos hε))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with t ht hb
  change t ≠ 0 at ht
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hb
  have small (x : ℝ) (hx : |x| ≤ |t|) : dist (t,x) 0 < δ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt hb (hx.trans_lt hb)
  have hj' := mv (t := t) (g := k t) (M := ε/2) (hj t)
    (fun x hx => (hd (small x hx)).1.2.2) (fun x hx => by
      have hk' := (hd (small x hx)).2
      rw [dist_zero_right,Real.norm_eq_abs] at hk'
      exact hk'.le)
  have hg' := mv (hg t) (fun x hx => (hd (small x hx)).1.2.1) hj'
  have hf' := mv (hf t) (fun x hx => (hd (small x hx)).1.1) hg' t le_rfl
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_pow]
  refine lt_of_le_of_lt ((div_le_iff₀ (pow_pos (abs_pos.mpr ht) 3)).mpr ?_) (half_lt_self hε)
  convert hf' using 1
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def shift (F : E → ℝ) (w v : E) (t s : ℝ) :=
  F (t • w + s • v) - F (s • v)

private def along (F : E → ℝ) (v x : E) := fderiv ℝ F x v

private theorem along_smooth {F : E → ℝ} {x : E} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n+1) F x) (v : E) : ContDiffAt ℝ n (along F v) x :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem ray_tendsto (w v : E) :
    Tendsto (fun p : ℝ × ℝ => p.1 • w + p.2 • v) (𝓝 0) (𝓝 0) := by
  simpa using (show Continuous (fun p : ℝ × ℝ => p.1 • w + p.2 • v) from by
    fun_prop).tendsto 0

private theorem test_tendsto (v : E) :
    Tendsto (fun p : ℝ × ℝ => p.2 • v) (𝓝 0) (𝓝 0) := by
  simpa using (show Continuous (fun p : ℝ × ℝ => p.2 • v) from by fun_prop).tendsto 0

private theorem shift_small {F : E → ℝ} (h : ContinuousAt F 0) (w v : E) :
    Tendsto (fun p : ℝ × ℝ => shift F w v p.1 p.2) (𝓝 0) (𝓝 0) := by
  simpa only [sub_self] using (h.tendsto.comp (ray_tendsto w v)).sub
    (h.tendsto.comp (test_tendsto v))

private theorem shift_deriv {F : E → ℝ} (h : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ F x)
    (w v : E) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      HasDerivAt (shift F w v p.1) (shift (along F v) w v p.1 p.2) p.2 := by
  filter_upwards [(ray_tendsto w v).eventually h,(test_tendsto v).eventually h] with p hp hq
  have hv : HasDerivAt (fun s : ℝ => s • v) v p.2 := by
    simpa using (hasDerivAt_id' p.2).smul_const v
  exact (hp.hasFDerivAt.comp_hasDerivAt p.2 (hv.const_add (p.1 • w))).sub
    (hq.hasFDerivAt.comp_hasDerivAt p.2 hv)

private theorem reverse_deriv {f : ℝ → ℝ} {s v : ℝ} (h : HasDerivAt f v (-s)) :
    HasDerivAt (fun x => f (-x)) (-v) s := by
  simpa using h.comp s (hasDerivAt_id' s).neg

theorem cubic_stencil {H : E → ℝ} (h : ContDiffAt ℝ 3 H 0) (w v : E) :
    Tendsto (fun t : ℝ => (H (t • (w+v)) - H (t • (w-v)) - H (t • v) + H (t • (-v))
      - 2*t*(fderiv ℝ H (t • w) v - fderiv ℝ H 0 v))/t^3) (𝓝[≠] 0) (𝓝 0) := by
  let H₁ := along H v
  let H₂ := along H₁ v
  let H₃ := along H₂ v
  let f := shift H w v
  let g := shift H₁ w v
  let j := shift H₂ w v
  let k := shift H₃ w v
  have h₁ : ContDiffAt ℝ 2 H₁ 0 := along_smooth (n := 2) h v
  have h₂ : ContDiffAt ℝ 1 H₂ 0 := along_smooth (n := 1) h₁ v
  have h₃ : ContDiffAt ℝ 0 H₃ 0 := along_smooth (n := 0) h₂ v
  have hF := shift_deriv ((h.eventually (by norm_num)).mono fun _ hx =>
    hx.differentiableAt (by norm_num)) w v
  have hG := shift_deriv ((h₁.eventually (by norm_num)).mono fun _ hx =>
    hx.differentiableAt (by norm_num)) w v
  have hJ := shift_deriv ((h₂.eventually (by norm_num)).mono fun _ hx =>
    hx.differentiableAt le_rfl) w v
  have hK := shift_small h₃.continuousAt w v
  have hr : Tendsto (fun p : ℝ × ℝ => (p.1,-p.2)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun p : ℝ × ℝ => (p.1,-p.2)) from by fun_prop).tendsto 0
  have he := third_bound (fun t s => f t s - f t (-s) - 2*s*g t 0)
    (fun t s => g t s + g t (-s) - 2*g t 0)
    (fun t s => j t s - j t (-s)) (fun t s => k t s + k t (-s))
    (by intro t; simp) (by intro t; simp only [neg_zero]; ring) (by intro t; simp)
    (by
      filter_upwards [hF,hG,hJ,hr.eventually hF,hr.eventually hG,hr.eventually hJ]
        with p hf hg hj hf' hg' hj'
      have h1 : HasDerivAt (fun x : ℝ => 2*x*g p.1 0) (2*g p.1 0) p.2 := by
        simpa only [mul_one] using ((hasDerivAt_id' p.2).const_mul 2).mul_const (g p.1 0)
      refine ⟨?_,?_,?_⟩
      · simpa only [sub_neg_eq_add] using (hf.sub (reverse_deriv hf')).sub h1
      · simpa only [← sub_eq_add_neg] using
          (hg.add (reverse_deriv hg')).sub_const (2*g p.1 0)
      · simpa only [sub_neg_eq_add] using hj.sub (reverse_deriv hj'))
    (by simpa only [add_zero] using hK.add (hK.comp hr))
  refine he.congr (fun t => ?_)
  dsimp [f,g,shift,H₁,along]
  rw [smul_add,smul_sub,smul_neg,neg_smul,zero_smul,add_zero,sub_eq_add_neg (t • w)]
  ring

#print axioms cubic_stencil

theorem mixed_from_rays {H : E → ℝ} (h : ContDiffAt ℝ 3 H 0)
    (w v : E) {a b q r : ℝ}
    (h₀ : Tendsto (fun t : ℝ => H (t • v) / t^2) (𝓝[≠] 0) (𝓝 r))
    (hplus : Tendsto (fun t : ℝ => (H (t • (w+v)) - H (t • v) - t^2*q) / t^3)
      (𝓝[≠] 0) (𝓝 a))
    (hminus : Tendsto (fun t : ℝ => (H (t • (w-v)) - H (t • (-v)) - t^2*q) / t^3)
      (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ => fderiv ℝ H (t • w) v / t^2) (𝓝[≠] 0) (𝓝 ((a-b)/2)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hh : HasDerivAt (fun t : ℝ => H (t • v)) (fderiv ℝ H 0 v) 0 := by
    have hd : DifferentiableAt ℝ H ((fun t : ℝ => t • v) 0) := by
      simpa using h.differentiableAt (by norm_num)
    simpa only [zero_smul] using hd.hasFDerivAt.comp_hasDerivAt 0 hv
  have hv₁ : Tendsto (fun t : ℝ => H (t • v) / t) (𝓝[≠] 0) (𝓝 0) := by
    have hm := h₀.mul ht
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hn
    change t ≠ 0 at hn
    field_simp
  have hz : H ((0:ℝ) • v) = 0 := by
    refine tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) ?_
    have hm := hv₁.mul ht
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hn
    change t ≠ 0 at hn
    exact div_mul_cancel₀ _ hn
  have he : fderiv ℝ H 0 v = 0 := by
    refine tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.mp hh) ?_
    refine hv₁.congr (fun t => ?_)
    rw [slope_def_field, hz,sub_zero,sub_zero]
  have hsum := ((hplus.sub hminus).sub (cubic_stencil h w v)).div_const 2
  rw [sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hn
  change t ≠ 0 at hn
  rw [he]
  field_simp
  ring

#print axioms mixed_from_rays

end ADM.Quantum.TorusModuli.Response
