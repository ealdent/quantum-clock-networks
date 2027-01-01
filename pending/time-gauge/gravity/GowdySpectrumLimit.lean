import GowdySpectrumMap
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


theorem keep_limit (i : ℕ) : Tendsto (fun n => keep n i) atTop (𝓝 1) := by
  refine (tendsto_natCast_div_add_atTop (1:ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  simp only [keep,if_pos hn]

theorem leak_limit (i : ℕ) : Tendsto (fun n => leak n i) atTop (𝓝 0) := by
  simpa only [leak,one_pow,sub_self,Real.sqrt_zero] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub ((keep_limit i).pow 2)).sqrt

theorem scale_gram_continuous (z w : Label) :
    Continuous (fun a => ⟪coherent z,coherent (scale a w)⟫_ℂ) := by
  simp only [coherent_gram,scale,Label.symp,Label.distanceSq,phase]
  fun_prop

theorem damp_gram_limit (u : ℕ → ℕ → ℝ) (c : ℝ)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 c)) (w z : Modes) :
    Tendsto (fun n => ⟪gen w,gen (damp (u n) z)⟫_ℂ) atTop
      (𝓝 ⟪gen w,gen (damp (fun _ => c) z)⟫_ℂ) := by
  obtain ⟨N,hN⟩ := w.property
  obtain ⟨M,hM⟩ := z.property
  have hw (i) (hi : max N M ≤ i) := hN i ((le_max_left _ _).trans hi)
  have hz (i) (hi : max N M ≤ i) := hM i ((le_max_right _ _).trans hi)
  have eq (a : ℕ → ℝ) : ⟪gen w,gen (damp a z)⟫_ℂ =
      ∏ i ∈ Finset.range (max N M), ⟪coherent (w.val i),coherent (scale (a i) (z.val i))⟫_ℂ :=
    gen_gram w (damp a z) hw (fun i hi => damp_zero _ _ (hz i hi))
  simp only [eq]
  refine tendsto_finset_prod _ fun i _ => ?_
  exact (scale_gram_continuous (w.val i) (z.val i)).continuousAt.tendsto.comp (hu i)

theorem D_diag (w : Modes) :
    Tendsto (fun n => ⟪gen w,D n (gen w)⟫_ℂ) atTop (𝓝 1) := by
  have h0 : damp (fun _ => 0) w = rest :=
    Subtype.ext (funext fun _ => scale_zero _)
  have h1 : damp (fun _ => 1) w = w :=
    Subtype.ext (funext fun _ => scale_one _)
  simp only [D_gen,inner_smul_right,env,sys]
  have h := (damp_gram_limit leak 0 leak_limit rest w).mul
    (damp_gram_limit keep 1 keep_limit w w)
  rwa [h0,h1,gen_inner,gen_inner,one_mul] at h

theorem D_gen_limit (w : Modes) : Tendsto (fun n => D n (gen w)) atTop (𝓝 (gen w)) := by
  have h : Tendsto (fun n => (⟪gen w,D n (gen w)⟫_ℂ).re) atTop (𝓝 1) :=
    Complex.continuous_re.continuousAt.tendsto.comp (D_diag w)
  have he : ‖gen w‖^2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ),gen_inner]; rfl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (lt_mem_nhds
    (show 1-ε^2/2 < (1:ℝ) by nlinarith [sq_pos_of_pos hε]))] with n hn
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [norm_sub_sq (𝕜 := ℂ),he]
  change 1 - 2 * (⟪gen w,D n (gen w)⟫_ℂ).re + _ < _
  change 1 - ε^2 / 2 < (⟪gen w,D n (gen w)⟫_ℂ).re at hn
  linarith [pow_le_pow_left₀ (norm_nonneg _) (D_bound n (gen w)) 2]

theorem D_limit (x : Sector) : Tendsto (fun n => D n x) atTop (𝓝 x) := by
  have ha (v : Coeff) : Tendsto (fun n => D n (combine gen v)) atTop (𝓝 (combine gen v)) := by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add a b h₁ h₂ => simp only [map_add]; exact h₁.add h₂
    | single w c =>
      simp only [combine,Finsupp.linearCombination_single,map_smul]
      exact tendsto_const_nhds.smul (D_gen_limit w)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨v,hv⟩ := gen_dense.exists_dist_lt x hp
  filter_upwards [Metric.tendsto_nhds.mp (ha v) _ hp] with n hn
  have e : dist (D n x) (D n (combine gen v)) ≤ dist x (combine gen v) := by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact D_bound n _
  apply lt_of_le_of_lt (dist_triangle4 _ (D n (combine gen v)) (combine gen v) _)
  rw [dist_comm (combine gen v)]
  linarith

theorem B_limit (x : Sector) : Tendsto (fun n => B n x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (D_limit x) _ (half_pos hε)] with n hn
  have e : dist (B n x) (D n x) ≤ dist (D n x) x := by
    rw [B,ContinuousLinearMap.comp_apply,dist_eq_norm,dist_eq_norm,←map_sub]
    exact D_bound n _
  exact lt_of_le_of_lt (dist_triangle _ (D n x) _) (by linarith)

#print axioms D_limit
#print axioms B_limit
end ADM.Gowdy.Operator.Spectrum.Regular
