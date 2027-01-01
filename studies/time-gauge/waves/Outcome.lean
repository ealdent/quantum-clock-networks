import Settled

/- What it means that every solution settles, for every kind of homogeneous
   space: its form, its final state, and the one time that its matter follows. -/
namespace Outcome
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Smooth Level Stands Undress Weigh Spread Second Tight Every Close Clocked Settled
open scoped ContDiff

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n} {f v ρ g u σ : ℝ → Shape n → V}

/-- **A solution that dies out has no product with any other solution**, for any
    smooth energy of the shape. -/
theorem dies (hU : ContDiff ℝ ∞ w.U) (r : w.Runs f v ρ) {A m : ℝ} (r' : w.Runs g u σ) (hg : Sm g) (Q' : Mild w g σ A m)
    (sy : ∀ s, 0 < s → inner ℂ (pack (g s)) (pack (ρ s)) = inner ℂ (pack (σ s)) (pack (f s)))
    (z1 : Tendsto (fun s => ‖pack (f s)‖) atTop (𝓝 0)) (z2 : Tendsto (fun s => ‖pack (v s)‖) atTop (𝓝 0)) {s : ℝ} (s0 : 0 < s) : Holds.share g u f v s = 0 := by
  obtain ⟨M, M0, F⟩ := calm hU r' hg Q'
  have lim : Tendsto (Holds.share g u f v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (F.mono fun t ht => ?_) (by simpa using (z2.const_mul M).add (z1.const_mul M))
    have n1 := norm_inner_le_norm (𝕜 := ℂ) (pack (g t)) (pack (v t))
    have n2 := norm_inner_le_norm (𝕜 := ℂ) (pack (u t)) (pack (f t))
    have m1 := mul_le_mul_of_nonneg_right ht.1 (norm_nonneg (pack (v t)))
    have m2 := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (pack (f t)))
    exact (norm_sub_le _ _).trans (add_le_add (n1.trans m1) (n2.trans m2))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t t0 => ?_)) lim
  exact product r r' sy s0 t0

/-- **No solution dies out**, if the constraint has a solution for the state and
    rate that are needed for the comparison. -/
theorem lives (hU : ContDiff ℝ ∞ w.U) (r : w.Runs f v ρ) {A m : ℝ} (r' : w.Runs g u σ) (hg : Sm g) (Q' : Mild w g σ A m)
    (sy : ∀ s, 0 < s → inner ℂ (pack (g s)) (pack (ρ s)) = inner ℂ (pack (σ s)) (pack (f s))) {s : ℝ} (s0 : 0 < s) (start : pack (g s) = pack (v s) ∧ pack (u s) = -pack (f s))
    (z1 : Tendsto (fun s => ‖pack (f s)‖) atTop (𝓝 0)) (z2 : Tendsto (fun s => ‖pack (v s)‖) atTop (𝓝 0)) : pack (f s) = 0 ∧ pack (v s) = 0 := by
  have h := dies hU r r' hg Q' sy z1 z2 s0
  simp only [Holds.share, Stays.cross] at h
  rw [start.1, start.2, inner_neg_left, sub_neg_eq_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖pack (v s)‖ ^ 2 + ‖pack (f s)‖ ^ 2 = 0 := by
    have := congrArg re h
    simpa [← ofReal_pow] using this
  have n1 := sq_nonneg ‖pack (v s)‖
  have n2 := sq_nonneg ‖pack (f s)‖
  exact ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)), norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))⟩

/-- **What is conserved for one solution.** The weight of the growing part minus
    that of the shrinking part is the same at every size. -/
theorem weight (hU : ContDiff ℝ ∞ w.U) (r : w.Runs f v ρ) (hf : Sm f) (sy : ∀ s, 0 < s → inner ℂ (pack (f s)) (pack (ρ s)) = inner ℂ (pack (ρ s)) (pack (f s))) {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) :
    ‖pack (grow 1 f v s)‖ ^ 2 - ‖pack (grow (-1) f v s)‖ ^ 2 = ‖pack (grow 1 f v t)‖ ^ 2 - ‖pack (grow (-1) f v t)‖ ^ 2 := by
  have e : ∀ s, 0 < s → Holds.share f v f v s = (-2 * I) * ((‖pack (grow 1 f v s)‖ ^ 2 - ‖pack (grow (-1) f v s)‖ ^ 2 : ℝ) : ℂ) := fun s s0 => by
    obtain ⟨of, ov, -⟩ := ok_all hU r hf s0
    obtain ⟨e1, e2⟩ := Close.parts of ov
    simp only [Holds.share, Stays.cross]
    rw [e1, e2]
    generalize pack (grow 1 f v s) = X
    generalize pack (grow (-1) f v s) = Y
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, map_neg, conj_I]
    have x : inner ℂ X X = ((‖X‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K X
    have y : inner ℂ Y Y = ((‖Y‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K Y
    rw [ofReal_sub, ofReal_pow, ofReal_pow]
    linear_combination (-2 * I) * x + 2 * I * y
  have h := product r r sy s0 t0
  rw [e s s0, e t t0] at h
  exact_mod_cast mul_left_cancel₀ (by simp : (-2 * I : ℂ) ≠ 0) h

variable [CompleteSpace V]

/-- **Every solution, as a whole, comes as close as one likes to waves with fixed
    amplitudes and matter that turns with one time**, and it stays that close for
    ever. -/
theorem whole (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∃ φ ψ : Shape n → V, Ok φ ∧ Ok ψ ∧ ∀ t, S ≤ t →
      ‖pack (f t) - (pack (wave w 1 φ t) + pack (wave w (-1) ψ t))‖ ≤ δ ∧ ‖pack (v t) - (-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t))‖ ≤ δ := by
  have T := F.toFirm
  obtain ⟨S₁, S11, h1⟩ := settled F r hf Q (ε := 1) (by norm_num) (by linarith : 0 < δ / 2)
  obtain ⟨S₂, S21, h2⟩ := settled F r hf Q (ε := -1) (by norm_num) (by linarith : 0 < δ / 2)
  have S1 : 1 ≤ max S₁ S₂ := S11.trans (le_max_left _ _)
  obtain ⟨of, ov, -⟩ := ok_all T.smooth r hf (by linarith : 0 < max S₁ S₂)
  have p1 := still_ok (w := w) (ε := 1) T of ov
  have p2 := still_ok (w := w) (ε := -1) T of ov
  refine ⟨max S₁ S₂, S1, _, _, p1, p2, fun t ht => ?_⟩
  have t0 : 0 < t := by linarith
  obtain ⟨of', ov', -⟩ := ok_all T.smooth r hf t0
  obtain ⟨e1, e2⟩ := Close.parts of' ov'
  have y1 := (apart_same T (ε := 1) (by norm_num) t0 p1 of' ov').le.trans (h1 _ (le_max_left _ _) t ht)
  have y2 := (apart_same T (ε := -1) (by norm_num) t0 p2 of' ov').le.trans (h2 _ (le_max_right _ _) t ht)
  revert e1 e2 y1 y2
  generalize pack (grow 1 f v t) = X₁
  generalize pack (grow (-1) f v t) = X₂
  generalize pack (wave w 1 (still w 1 f v (max S₁ S₂)) t) = W₁
  generalize pack (wave w (-1) (still w (-1) f v (max S₁ S₂)) t) = W₂
  intro e1 e2 y1 y2
  rw [e1, e2]
  constructor
  · rw [show X₁ + X₂ - (W₁ + W₂) = (X₁ - W₁) + (X₂ - W₂) by abel]; exact (norm_add_le _ _).trans (by linarith)
  · rw [← smul_sub, norm_smul, norm_neg, norm_I, one_mul, show X₁ - X₂ - (W₁ - W₂) = (X₁ - W₁) - (X₂ - W₂) by abel]; exact (norm_sub_le _ _).trans (by linarith)

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] in
/-- Something that changes less and less tends to a limit. -/
theorem tends {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℝ → E} (d : ∀ δ : ℝ, 0 < δ → ∃ S : ℝ, ∀ b, S ≤ b → ∀ t, b ≤ t → ‖F t - F b‖ ≤ δ) : ∃ L, Tendsto F atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun e e0 => ?_)
  obtain ⟨S, h⟩ := d (e / 2) (by linarith)
  exact ⟨S, fun t ht => by rw [dist_eq_norm]; exact (h S le_rfl t ht).trans_lt (by linarith)⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem near {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {L : E} (h : Tendsto F atTop (𝓝 L)) {δ : ℝ} (δ0 : 0 < δ) : ∃ S : ℝ, ∀ t, S ≤ t → ‖F t - L‖ ≤ δ := by
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp h δ δ0
  exact ⟨S, fun t ht => by rw [← dist_eq_norm]; exact (hS t ht).le⟩

/-- **The final state.** With its phases and the one time taken out, every
    solution tends to one state. -/
theorem limit (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ L : UniformSpace.Completion (States n V), Tendsto (fun t => (pack (still w ε f v t) : UniformSpace.Completion (States n V))) atTop (𝓝 L) :=
  tends fun δ δ0 => by
    obtain ⟨S, -, h⟩ := settled F r hf Q hε δ0
    exact ⟨S, fun b hb t ht => by rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]; exact h b hb t ht⟩

/-- **One exact time for the matter of every solution.** There is one state θ of
    the matter so that the matter of the growing part of the solution comes as
    close as one likes to θ, turned by Schrödinger's equation for the time of
    `Clock`, for all quantities M of the matter at once. -/
theorem one_time (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ θ : (V →L[ℂ] V) →L[ℂ] ℂ,
      (∀ δ : ℝ, 0 < δ → ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s → ∀ M, ‖matter (pack (grow ε f v s)) M - θ (later w.H (ε * Clock.time w.k w.q s) M)‖ ≤ δ * ‖M‖) ∧
      (∀ M, (∀ x, 0 ≤ (inner ℂ x (M x)).re) → 0 ≤ (θ M).re) ∧
      Tendsto (fun s => ‖pack (grow ε f v s)‖ ^ 2) atTop (𝓝 (θ 1).re) := by
  have T := F.toFirm
  obtain ⟨S₀, S01, h₀⟩ := settled F r hf Q hε one_pos
  let N := ‖pack (still w ε f v S₀)‖ + 1
  have N0 : 0 < N := by positivity
  have nb : ∀ t, S₀ ≤ t → ‖pack (still w ε f v t)‖ ≤ N := fun t ht => by
    have h1 := h₀ S₀ le_rfl t ht
    have h3 := norm_le_norm_add_norm_sub' (pack (still w ε f v t)) (pack (still w ε f v S₀))
    simp only [N]; linarith
  obtain ⟨θ, hθ⟩ := tends (F := fun t => matter (pack (still w ε f v t))) fun δ δ0 => by
    obtain ⟨S, -, h⟩ := settled F r hf Q hε (δ := δ / (2 * N)) (by positivity)
    refine ⟨max S₀ S, fun b hb t ht => ?_⟩
    have b0 := (le_max_left _ _).trans hb
    calc _ ≤ _ := matter_close _ _
      _ ≤ δ / (2 * N) * (N + N) := mul_le_mul (h b ((le_max_right _ _).trans hb) t ht) (add_le_add (nb t (b0.trans ht)) (nb b b0)) (by positivity) (by positivity)
      _ = δ := by field_simp; ring
  have at_M : ∀ M, Tendsto (fun t => matter (pack (still w ε f v t)) M) atTop (𝓝 (θ M)) := fun M => ((ContinuousLinearMap.apply ℂ ℂ M).continuous.tendsto θ).comp hθ
  refine ⟨θ, fun δ δ0 => ?_, fun M pos => ?_, ?_⟩
  · obtain ⟨S, hS⟩ := near hθ δ0
    refine ⟨max S 1, le_max_right _ _, fun s hs M => ?_⟩
    obtain ⟨of, ov, -⟩ := ok_all T.smooth r hf (by linarith [(le_max_right S 1).trans hs] : 0 < s)
    rw [matter_later T ε of ov, ← ContinuousLinearMap.sub_apply]
    have k := hS s ((le_max_left _ _).trans hs)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul k (later_le w.sym _ M) (norm_nonneg _) δ0.le)
  · refine ge_of_tendsto' ((continuous_re.tendsto _).comp (at_M M)) fun t => ?_
    simp only [Function.comp, matter_is, inner_is]
    rw [show (∫ x, inner ℂ (pack (still w ε f v t) x) (on M (pack (still w ε f v t)) x)).re = ∫ x, (inner ℂ (pack (still w ε f v t) x) (on M (pack (still w ε f v t)) x)).re from (integral_re (fits _ _)).symm]
    exact integral_nonneg fun x => by rw [on_at]; exact pos _
  · refine ((continuous_re.tendsto _).comp (at_M 1)).congr' ((eventually_ge_atTop 1).mono fun t ht => ?_)
    obtain ⟨of, ov, -⟩ := ok_all T.smooth r hf (by linarith : 0 < t)
    have e : on (1 : V →L[ℂ] V) (pack (still w ε f v t)) = pack (still w ε f v t) := by ext x; rw [on_at]; rfl
    have n : ‖pack (grow ε f v t)‖ = ‖pack (still w ε f v t)‖ := by
      rw [← back (w := w) f v ε t]
      have o := still_ok (w := w) (ε := ε) T of ov
      exact Lasts.size_wave (w := w) hε (top_two o.1) o.2 (by linarith)
    simp only [Function.comp, matter_is]
    rw [e, inner_self_eq_norm_sq_to_K, n]; norm_cast

#print axioms dies
#print axioms lives
#print axioms weight
#print axioms whole
#print axioms limit
#print axioms one_time
end Outcome
