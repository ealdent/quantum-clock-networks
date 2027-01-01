import Paired

/- The power 1/2 is the limit. If the energy falls more slowly, no history that obeys Schrödinger's equation with this energy stays close to a solution of the equation without time. -/
namespace Threshold
open Complex Set Filter Topology Sinks Beside
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An energy that is the same for all states and falls with the power `-q` of the volume. -/
noncomputable def even (c q v : ℝ) : E →L[ℂ] E := ((c * v ^ (-q) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E

/-- The square root of the energy of a solution, with empty space counted. -/
noncomputable def root (c q v : ℝ) : ℝ := √(1 + c * v ^ (-q))

variable {c q κ a : ℝ} {g f ψ : ℝ → E}

theorem root_rate (c0 : 0 < c) {v : ℝ} (hv : 0 < v) : HasDerivAt (root c q) (-q / v * (c * v ^ (-q)) / (2 * root c q v)) v := by
  have p := Real.rpow_pos_of_pos hv (-q)
  have k : 0 < 1 + c * v ^ (-q) := by positivity
  exact ((((power (p := -q) hv).const_mul c).const_add 1).sqrt k.ne').congr_deriv (by simp only [root]; ring)

theorem root_sq (c0 : 0 < c) {v : ℝ} (hv : 0 < v) : root c q v ^ 2 = 1 + c * v ^ (-q) := by
  have p := Real.rpow_pos_of_pos hv (-q)
  exact Real.sq_sqrt (by positivity)

theorem root_gt (c0 : 0 < c) {v : ℝ} (hv : 0 < v) : 1 < root c q v := by
  have p := Real.rpow_pos_of_pos hv (-q)
  rw [root, Real.lt_sqrt zero_le_one]
  have : 0 < c * v ^ (-q) := by positivity
  linarith

/-- The part `x` of a solution is bounded. -/
theorem half_bounded (c0 : 0 < c) (q0 : 0 < q) (a0 : 0 < a) (t : Timeless (even c q) κ a g f) : ∃ B, 0 ≤ B ∧ ∀ v, a ≤ v → ‖g v + f v‖ ≤ B ∧ ‖g v - f v‖ ≤ B := by
  -- `|g + f|² (1 + K) + |g - f|²` does not rise.
  let W : ℝ → ℝ := fun v => ‖g v + f v‖ ^ 2 * (1 + c * v ^ (-q)) + ‖g v - f v‖ ^ 2
  have d : ∀ v ∈ Ici a, HasDerivAt W (‖g v + f v‖ ^ 2 * (c * (-q / v * v ^ (-q)))) v := fun v hv => by
    have v0 := a0.trans_le hv
    have h1 := sized ((t.grow v hv).add (t.shrink v hv))
    have h2 := sized ((t.grow v hv).sub (t.shrink v hv))
    refine ((h1.mul (((power (p := -q) v0).const_mul c).const_add 1)).add h2).congr_deriv ?_
    have e1 : -(I * (κ : ℂ)) • (g v + (1 / 2 : ℂ) • even c q v (g v + f v)) + (I * (κ : ℂ)) • (f v + (1 / 2 : ℂ) • even c q v (g v + f v)) = -(I * (κ : ℂ)) • (g v - f v) := by module
    have e2 : -(I * (κ : ℂ)) • (g v + (1 / 2 : ℂ) • even c q v (g v + f v)) - (I * (κ : ℂ)) • (f v + (1 / 2 : ℂ) • even c q v (g v + f v)) = -(I * ((κ * (1 + c * v ^ (-q)) : ℝ) : ℂ)) • (g v + f v) := by
      simp only [even, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
      push_cast; module
    rw [e1, e2]
    simp only [Pi.add_apply, Pi.sub_apply]
    have r : (⟪g v - f v, g v + f v⟫_ℂ).im = -(⟪g v + f v, g v - f v⟫_ℂ).im := by rw [← inner_conj_symm, conj_im]
    simp only [inner_smul_right, neg_mul, neg_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, r]
    ring
  have anti : AntitoneOn W (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun v hv => (d v hv).continuousAt.continuousWithinAt) (fun v hv => (d v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
    have hv' : a ≤ v := interior_subset hv
    have v0 := a0.trans_le hv'
    rw [(d v hv').deriv]
    have p := Real.rpow_pos_of_pos v0 (-q)
    have : 0 ≤ c * (q / v * v ^ (-q)) := by positivity
    have := mul_nonneg (sq_nonneg ‖g v + f v‖) this
    have e : ‖g v + f v‖ ^ 2 * (c * (-q / v * v ^ (-q))) = -(‖g v + f v‖ ^ 2 * (c * (q / v * v ^ (-q)))) := by ring
    rw [e]; linarith
  refine ⟨√(W a), Real.sqrt_nonneg _, fun v hv => ?_⟩
  have v0 := a0.trans_le hv
  have p := Real.rpow_pos_of_pos v0 (-q)
  have le : W v ≤ W a := anti (mem_Ici.mpr le_rfl) hv hv
  have k : 0 ≤ ‖g v + f v‖ ^ 2 * (c * v ^ (-q)) := by positivity
  have k1 := sq_nonneg ‖g v + f v‖
  have k2 := sq_nonneg ‖g v - f v‖
  simp only [W] at le ⊢
  constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> linarith

/-- **The limit is sharp.** Let the energy fall with a power of at most 1/2. If a solution of the equation without time approaches a history that obeys Schrödinger's equation, then this history is zero at every volume. -/
theorem never (c0 : 0 < c) (q0 : 0 < q) (q1 : q ≤ 1 / 2) (κ0 : 0 < κ) (a0 : 0 < a) (t : Timeless (even c q) κ a g f) (l : Lives (even c q) κ a ψ)
    (close : Tendsto (fun v => g v - ψ v) atTop (𝓝 0)) : ∀ v, a ≤ v → ψ v = 0 := by
  have rate : ∀ v, a ≤ v → HasDerivAt ψ (-(I * ((κ * (1 + c * v ^ (-q) / 2) : ℝ) : ℂ)) • ψ v) v := fun v hv => (l v hv).congr_deriv (by
    simp only [even, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]; push_cast; module)
  -- The size of the history does not change.
  have size : ∀ v, a ≤ v → ‖ψ v‖ = ‖ψ a‖ := fun v hv => by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    refine constant_of_has_deriv_right_zero (f := fun t => ‖ψ t‖ ^ 2) (a := a) (b := v) (fun t ht => (sized (rate t ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => ((sized (rate t ht.1)).congr_deriv ?_).hasDerivWithinAt) v (right_mem_Icc.mpr hv)
    have r' : (⟪ψ t, ψ t⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
    simp [inner_smul_right, r']
  by_contra no
  push_neg at no
  obtain ⟨w, hw, nz⟩ := no
  set P := ‖ψ a‖ with hP
  have P0 : 0 < P := by rw [← size w hw]; exact norm_pos_iff.mpr nz
  obtain ⟨B, B0, hB⟩ := half_bounded c0 q0 a0 t
  set n := root c q with hn
  let A : ℝ → E := fun v => (n v : ℂ) • (g v + f v) + (g v - f v)
  let r : ℝ → ℂ := fun v => ⟪ψ v, A v⟫_ℂ
  let n' : ℝ → ℝ := fun v => -q / v * (c * v ^ (-q)) / (2 * n v)
  have dA : ∀ v, a ≤ v → HasDerivAt A ((n' v : ℂ) • (g v + f v) + -(I * ((κ * n v : ℝ) : ℂ)) • A v) v := fun v hv => by
    have v0 := a0.trans_le hv
    have h1 := (t.grow v hv).add (t.shrink v hv)
    have h2 := (t.grow v hv).sub (t.shrink v hv)
    have hr : HasDerivAt (fun v => (n v : ℂ)) ((n' v : ℝ) : ℂ) v := (root_rate c0 v0).ofReal_comp
    refine ((hr.smul h1).add h2).congr_deriv ?_
    have s : ((c * v ^ (-q) : ℝ) : ℂ) = (n v : ℂ) ^ 2 - 1 := by
      have := root_sq (q := q) c0 v0
      rw [← ofReal_pow, hn, this]; push_cast; ring
    simp only [A, even, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, s, Pi.add_apply]
    push_cast
    module
  have n0 : ∀ v, a ≤ v → 1 < n v := fun v hv => root_gt c0 (a0.trans_le hv)
  -- The solution approaches the history, so `r` goes to a positive number.
  have fade : Tendsto (fun v => n v - 1) atTop (𝓝 0) := by
    have t1 := (tendsto_rpow_neg_atTop q0).const_mul c
    have t2 := ((t1.const_add 1).sqrt).sub_const 1
    simpa [n, root] using t2
  have near : Tendsto (fun v => A v - (2 : ℂ) • ψ v) atTop (𝓝 0) := by
    have t1 : Tendsto (fun v => ((n v - 1 : ℝ) : ℂ) • (g v + f v)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun v => |n v - 1| * B) ?_ (by simpa using fade.abs.mul_const B)
      filter_upwards [eventually_ge_atTop a] with v hv
      rw [norm_smul, norm_real, Real.norm_eq_abs]
      gcongr; exact (hB v hv).1
    have t2 := t1.add (close.const_smul (2 : ℂ))
    rw [smul_zero, add_zero] at t2
    refine t2.congr fun v => ?_
    simp only [A]; push_cast; module
  have lim : Tendsto (fun v => r v - ((2 * P ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun v => P * ‖A v - (2 : ℂ) • ψ v‖) ?_ (by simpa using near.norm.const_mul P)
    filter_upwards [eventually_ge_atTop a] with v hv
    have e : r v - ((2 * P ^ 2 : ℝ) : ℂ) = ⟪ψ v, A v - (2 : ℂ) • ψ v⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, size v hv]; push_cast; rfl
    rw [e, ← size v hv]
    exact norm_inner_le_norm _ _
  have limIm : Tendsto (fun v => (r v).im) atTop (𝓝 0) := by
    have := (continuous_im.tendsto 0).comp lim
    simpa only [Function.comp_def, sub_im, ofReal_im, sub_zero, zero_im] using this
  have limRe : Tendsto (fun v => (r v).re) atTop (𝓝 (2 * P ^ 2)) := by
    have := ((continuous_re.tendsto 0).comp lim).add_const (2 * P ^ 2)
    simpa [Function.comp_def, ← ofReal_pow] using this
  have dr : ∀ v, a ≤ v → HasDerivAt r (((I * ((κ * (1 + c * v ^ (-q) / 2 - n v) : ℝ) : ℂ)) * r v) + (n' v : ℂ) * ⟪ψ v, g v + f v⟫_ℂ) v := fun v hv => by
    refine (HasDerivAt.inner ℂ (rate v hv) (dA v hv)).congr_deriv ?_
    simp only [r, inner_add_right, inner_smul_right, inner_smul_left, map_neg, map_mul, conj_I, conj_ofReal]
    push_cast; ring
  -- But its phase turns without end.
  obtain ⟨b, hb⟩ := (limRe.eventually_const_le (show P ^ 2 < 2 * P ^ 2 by nlinarith [pow_pos P0 2])).exists_forall_of_atTop
  set b₁ := max (max a 1) b with hb₁
  have big : ∀ v, b₁ ≤ v → a ≤ v ∧ 1 ≤ v ∧ b ≤ v := fun v hv => ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hv), (le_max_right _ _).trans ((le_max_left _ _).trans hv), (le_max_right _ _).trans hv⟩
  set C := κ * c ^ 2 / (4 * (2 + c)) with hC
  have C0 : 0 < C := by positivity
  have turn : ∀ v, b₁ ≤ v → C / v ≤ κ * (1 + c * v ^ (-q) / 2 - n v) := fun v hv => by
    obtain ⟨h1, h2, -⟩ := big v hv
    have v0 : 0 < v := by linarith
    set k := c * v ^ (-q) with hk
    have p := Real.rpow_pos_of_pos v0 (-q)
    have k0 : 0 < k := by positivity
    have kc : k ≤ c := by
      have : v ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith)
      rw [hk]; nlinarith
    have ks : c ^ 2 / v ≤ k ^ 2 := by
      have : v⁻¹ ≤ (v ^ (-q)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul v0.le, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le h2 (by push_cast; linarith)
      calc c ^ 2 / v = c ^ 2 * v⁻¹ := by ring
        _ ≤ c ^ 2 * (v ^ (-q)) ^ 2 := by gcongr
        _ = k ^ 2 := by rw [hk]; ring
    have sq : n v ^ 2 = 1 + k := root_sq c0 v0
    have n1 := n0 v h1
    have up : n v ≤ 1 + k / 2 := by nlinarith [sq_nonneg k]
    have e : (1 + k / 2 - n v) * (1 + k / 2 + n v) = k ^ 2 / 4 := by linear_combination -sq
    have lo : c ^ 2 / v / 4 ≤ (1 + k / 2 - n v) * (2 + c) := by
      calc c ^ 2 / v / 4 ≤ k ^ 2 / 4 := by gcongr
        _ = (1 + k / 2 - n v) * (1 + k / 2 + n v) := e.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : C / v = κ * (c ^ 2 / v / 4 / (2 + c)) := by rw [hC]; field_simp
    rw [e2]
    gcongr
    rwa [div_le_iff₀ (by positivity)]
  let G : ℝ → ℝ := fun v => (r v).im - C * P ^ 2 * Real.log v - P * B * n v
  have dG : ∀ v ∈ Ici b₁, HasDerivAt G ((((I * ((κ * (1 + c * v ^ (-q) / 2 - n v) : ℝ) : ℂ)) * r v) + (n' v : ℂ) * ⟪ψ v, g v + f v⟫_ℂ).im - C * P ^ 2 * v⁻¹ - P * B * n' v) v := fun v hv => by
    obtain ⟨h1, h2, -⟩ := big v hv
    have v0 : 0 < v := by linarith
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt v (dr v h1)).sub ((Real.hasDerivAt_log v0.ne').const_mul _)).sub ((root_rate c0 v0).const_mul _)
  have up : MonotoneOn G (Ici b₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici b₁) (fun v hv => (dG v hv).continuousAt.continuousWithinAt) (fun v hv => (dG v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
    have hv := interior_subset hv
    obtain ⟨h1, h2, h3⟩ := big v hv
    have v0 : 0 < v := by linarith
    rw [(dG v hv).deriv]
    have re := hb v h3
    have tu := turn v hv
    have n'0 : n' v ≤ 0 := by
      have := Real.rpow_pos_of_pos v0 (-q)
      have := n0 v h1
      have : 0 ≤ q / v * (c * v ^ (-q)) / (2 * n v) := by positivity
      have e : n' v = -(q / v * (c * v ^ (-q)) / (2 * n v)) := by simp only [n']; ring
      rw [e]; linarith
    have im : (⟪ψ v, g v + f v⟫_ℂ).im ≤ P * B := by
      calc _ ≤ ‖ψ v‖ * ‖g v + f v‖ := (im_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ P * B := by rw [size v h1]; gcongr; exact (hB v h1).1
    have k1 := mul_le_mul_of_nonpos_left im n'0
    have k2 : C / v * P ^ 2 ≤ κ * (1 + c * v ^ (-q) / 2 - n v) * (r v).re := by
      have := mul_le_mul tu re (by positivity) (le_trans (by positivity) tu)
      exact this
    have e : ((I * ((κ * (1 + c * v ^ (-q) / 2 - n v) : ℝ) : ℂ)) * r v + (n' v : ℂ) * ⟪ψ v, g v + f v⟫_ℂ).im = κ * (1 + c * v ^ (-q) / 2 - n v) * (r v).re + n' v * (⟪ψ v, g v + f v⟫_ℂ).im := by
      simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
    rw [e]
    have e3 : C / v * P ^ 2 = C * P ^ 2 * v⁻¹ := by ring
    rw [e3] at k2
    nlinarith
  have grows : Tendsto (fun v => (r v).im) atTop atTop := by
    have t1 : Tendsto (fun v => G b₁ + C * P ^ 2 * Real.log v) atTop atTop := tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' _ ?_ t1
    filter_upwards [eventually_ge_atTop b₁] with v hv
    have := up (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
    have n1 := n0 v (big v hv).1
    have : 0 ≤ P * B * n v := by positivity
    simp only [G] at *
    linarith
  exact not_tendsto_atTop_of_tendsto_nhds limIm grows

end Threshold

#print axioms Threshold.never
