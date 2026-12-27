import Every

/- What it means that every solution settles: its final state, what is conserved,
   and the time that its matter follows. -/
namespace Close
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Smooth Level Stands Undress Every
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C G : ℝ} {f v ρ g u σ : ℝ → Shape n → V}

/-- A solution is the sum of its growing and its shrinking part. -/
theorem parts {s : ℝ} (of : Ok (f s)) (ov : Ok (v s)) :
    pack (f s) = pack (grow 1 f v s) + pack (grow (-1) f v s) ∧ pack (v s) = (-I) • (pack (grow 1 f v s) - pack (grow (-1) f v s)) := by
  have o1 := grow_ok (ε := 1) of ov
  have o2 := grow_ok (ε := -1) of ov
  constructor
  · ext x; rw [add_at, of.at_, o1.at_, o2.at_]; simp only [grow]; push_cast; module
  · ext x; rw [smul_at, sub_at, ov.at_, o1.at_, o2.at_]; simp only [grow]; push_cast
    linear_combination (norm := module) (I_mul_I) • v s x

theorem wave_sub {φ ψ : Shape n → V} (ε s : ℝ) (x : Shape n) : wave w ε (fun x => φ x - ψ x) s x = wave w ε φ s x - wave w ε ψ s x := by
  simp only [wave, dress, map_sub, smul_sub]

variable [CompleteSpace V]

/-- A trial solution stays as close to the growing part as its state is to the
    still state. -/
theorem apart_same (T : Tame w C G) {ε s : ℝ} (hε : ε * ε = 1) (s0 : 0 < s) {φ : Shape n → V} (oφ : Ok φ) (of : Ok (f s)) (ov : Ok (v s)) :
    ‖pack (grow ε f v s) - pack (wave w ε φ s)‖ = ‖pack (still w ε f v s) - pack φ‖ := by
  have o := still_ok (w := w) (ε := ε) T.toFirm of ov
  have o1 : Ok (wave w ε φ s) := oφ.dress T.toFirm _ _ _ _
  have o2 := o.sub oφ
  rw [← pack_sub (grow_ok of ov) o1, ← pack_sub o oφ, ← Lasts.size_wave (w := w) hε (top_two o2.1) o2.2 s0]
  congr 2; funext x
  rw [wave_sub, back]

/-- **Every solution, as a whole, comes close to waves with fixed amplitudes and
    matter that turns with one time.** The larger the size a, the smaller the
    difference, and it stays small for ever. -/
theorem whole (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) (hm : m ≤ 3 * w.q - 2 * w.r) :
    ∃ S B : ℝ, 1 ≤ S ∧ 0 ≤ B ∧ ∀ b, S ≤ b → ∃ φ ψ : Shape n → V, Ok φ ∧ Ok ψ ∧ ∀ t, b ≤ t →
      ‖pack (f t) - (pack (wave w 1 φ t) + pack (wave w (-1) ψ t))‖ ≤ B * b ^ (-((m - 1) / 2)) ∧
      ‖pack (v t) - (-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t))‖ ≤ B * b ^ (-((m - 1) / 2)) := by
  obtain ⟨S₁, B₁, S11, B10, o, h1⟩ := settles T a hf Q hm (ε := 1) (by norm_num)
  obtain ⟨S₂, B₂, S21, B20, -, h2⟩ := settles T a hf Q hm (ε := -1) (by norm_num)
  refine ⟨max S₁ S₂, B₁ + B₂, S11.trans (le_max_left _ _), add_nonneg B10 B20, fun b hb => ?_⟩
  have b1 := (le_max_left _ _).trans hb
  have b2 := (le_max_right _ _).trans hb
  obtain ⟨of, ov⟩ := o b b1
  have p1 := still_ok (w := w) (ε := 1) T.toFirm of ov
  have p2 := still_ok (w := w) (ε := -1) T.toFirm of ov
  refine ⟨_, _, p1, p2, fun t ht => ?_⟩
  obtain ⟨of', ov'⟩ := o t (b1.trans ht)
  have t0 : 0 < t := by linarith
  obtain ⟨e1, e2⟩ := parts of' ov'
  have y1 := (apart_same T (ε := 1) (by norm_num) t0 p1 of' ov').le.trans (h1 b b1 t ht)
  have y2 := (apart_same T (ε := -1) (by norm_num) t0 p2 of' ov').le.trans (h2 b b2 t ht)
  revert e1 e2 y1 y2
  generalize pack (grow 1 f v t) = X₁
  generalize pack (grow (-1) f v t) = X₂
  generalize pack (wave w 1 (still w 1 f v b) t) = W₁
  generalize pack (wave w (-1) (still w (-1) f v b) t) = W₂
  intro e1 e2 y1 y2
  rw [e1, e2, add_mul]
  constructor
  · rw [show X₁ + X₂ - (W₁ + W₂) = (X₁ - W₁) + (X₂ - W₂) by abel]; exact (norm_add_le _ _).trans (add_le_add y1 y2)
  · rw [← smul_sub, norm_smul, norm_neg, norm_I, one_mul, show X₁ - X₂ - (W₁ - W₂) = (X₁ - W₁) - (X₂ - W₂) by abel]; exact (norm_sub_le _ _).trans (add_le_add y1 y2)

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] in
/-- Something whose later changes are bounded by B b^(-δ) tends to a limit. -/
theorem tends {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℝ → E} {S B δ : ℝ} (δ0 : 0 < δ) (d : ∀ b, S ≤ b → ∀ t, b ≤ t → ‖F t - F b‖ ≤ B * b ^ (-δ)) :
    ∃ L, Tendsto F atTop (𝓝 L) ∧ ∀ t, S ≤ t → ‖F t - L‖ ≤ B * t ^ (-δ) := by
  have z : Tendsto (fun b : ℝ => B * b ^ (-δ)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop δ0).const_mul B
  have cs : CauchySeq F := by
    refine Metric.cauchySeq_iff'.mpr fun e e0 => ?_
    obtain ⟨N, hN⟩ := ((z.eventually (gt_mem_nhds e0)).and (eventually_ge_atTop S)).exists
    exact ⟨N, fun t ht => by rw [dist_eq_norm]; exact (d N hN.2 t ht).trans_lt hN.1⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨L, hL, fun t ht => ?_⟩
  rw [norm_sub_rev]
  exact le_of_tendsto ((hL.sub_const (F t)).norm) ((eventually_ge_atTop t).mono fun b hb => d t ht b hb)

/-- **The final state.** With its phases and the one time taken out, every
    solution tends to one state, with an explicit rate. -/
theorem limit (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) (hm : m ≤ 3 * w.q - 2 * w.r) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ S B : ℝ, 1 ≤ S ∧ 0 ≤ B ∧ ∃ L : UniformSpace.Completion (States n V), ∀ t, S ≤ t → ‖(pack (still w ε f v t) : UniformSpace.Completion (States n V)) - L‖ ≤ B * t ^ (-((m - 1) / 2)) := by
  obtain ⟨S, B, S1, B0, -, h⟩ := settles T a hf Q hm hε
  have m1 := Q.one
  obtain ⟨L, -, hL⟩ := tends (F := fun t => (pack (still w ε f v t) : UniformSpace.Completion (States n V))) (S := S) (B := B) (by linarith : 0 < (m - 1) / 2) fun b hb t ht => by
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]; exact h b hb t ht
  exact ⟨S, B, S1, B0, L, hL⟩

/-! ## What is conserved -/

omit [CompleteSpace V] in
/-- **A product of any two solutions is conserved**, if what thins out is
    symmetric. -/
theorem product (a : w.Runs f v ρ) (b : w.Runs g u σ) (sy : ∀ s, 0 < s → inner ℂ (pack (g s)) (pack (ρ s)) = inner ℂ (pack (σ s)) (pack (f s))) {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) :
    Holds.share g u f v s = Holds.share g u f v t := by
  have d : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (Holds.share g u f v) 0 (Set.Ioi 0) x := fun x hx => by
    refine ((turning a b hx).congr_deriv ?_).hasDerivWithinAt
    rw [sy x hx, sub_self, mul_zero]
  have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (fun x _ => by simp) t0 s0
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- The product, in terms of the still states: the growing parts count positive,
    the shrinking ones negative. -/
theorem product_is (T : Tame w C G) {s : ℝ} (of : Ok (f s)) (ov : Ok (v s)) (og : Ok (g s)) (ou : Ok (u s)) :
    Holds.share g u f v s = (-2 * I) * (inner ℂ (pack (still w 1 g u s)) (pack (still w 1 f v s)) - inner ℂ (pack (still w (-1) g u s)) (pack (still w (-1) f v s))) := by
  have k : ∀ ε : ℝ, inner ℂ (pack (still w ε g u s)) (pack (still w ε f v s)) = inner ℂ (pack (grow ε g u s)) (pack (grow ε f v s)) := fun ε => by
    rw [← seen T.toFirm (still_ok (w := w) (ε := ε) T.toFirm og ou) of ov, back]
  obtain ⟨e1, e2⟩ := parts of ov
  obtain ⟨e3, e4⟩ := parts og ou
  rw [k, k]
  simp only [Holds.share, Stays.cross]
  rw [e1, e2, e3, e4]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, map_neg, conj_I]
  ring

omit [CompleteSpace V] in
/-- **A solution that dies out has no product with any other solution.** -/
theorem dies (T : Tame w C G) (a : w.Runs f v ρ) {A m : ℝ} (b : w.Runs g u σ) (hg : Sm g) (Q' : Quiet w C g σ A m)
    (sy : ∀ s, 0 < s → inner ℂ (pack (g s)) (pack (ρ s)) = inner ℂ (pack (σ s)) (pack (f s)))
    (z1 : Tendsto (fun s => ‖pack (f s)‖) atTop (𝓝 0)) (z2 : Tendsto (fun s => ‖pack (v s)‖) atTop (𝓝 0)) {s : ℝ} (s0 : 0 < s) : Holds.share g u f v s = 0 := by
  obtain ⟨S, M, S1, M0, F⟩ := facts T b hg Q'
  have lim : Tendsto (Holds.share g u f v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop S).mono fun t ht => ?_) (by simpa using (z2.const_mul M).add (z1.const_mul M))
    obtain ⟨⟨o1, o2⟩, ⟨x1, x2⟩, -⟩ := F t ht
    have n1 := norm_inner_le_norm (𝕜 := ℂ) (pack (g t)) (pack (v t))
    have n2 := norm_inner_le_norm (𝕜 := ℂ) (pack (u t)) (pack (f t))
    have m1 := mul_le_mul_of_nonneg_right ((low_norm T.toFirm (top_two o1.1) o1.2).trans x1) (norm_nonneg (pack (v t)))
    have m2 := mul_le_mul_of_nonneg_right ((low_norm T.toFirm (top_two o2.1) o2.2).trans x2) (norm_nonneg (pack (f t)))
    exact (norm_sub_le _ _).trans (add_le_add (n1.trans m1) (n2.trans m2))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t t0 => ?_)) lim
  exact product a b sy s0 t0

omit [CompleteSpace V] in
/-- **No solution dies out**, if the constraint has a solution for the state and
    rate that are needed for the comparison. -/
theorem lives (T : Tame w C G) (a : w.Runs f v ρ) {A m : ℝ} (b : w.Runs g u σ) (hg : Sm g) (Q' : Quiet w C g σ A m)
    (sy : ∀ s, 0 < s → inner ℂ (pack (g s)) (pack (ρ s)) = inner ℂ (pack (σ s)) (pack (f s))) {s : ℝ} (s0 : 0 < s) (start : pack (g s) = pack (v s) ∧ pack (u s) = -pack (f s))
    (z1 : Tendsto (fun s => ‖pack (f s)‖) atTop (𝓝 0)) (z2 : Tendsto (fun s => ‖pack (v s)‖) atTop (𝓝 0)) : pack (f s) = 0 ∧ pack (v s) = 0 := by
  have h := dies T a b hg Q' sy z1 z2 s0
  simp only [Holds.share, Stays.cross] at h
  rw [start.1, start.2, inner_neg_left, sub_neg_eq_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖pack (v s)‖ ^ 2 + ‖pack (f s)‖ ^ 2 = 0 := by 
    have := congrArg re h
    simpa [← ofReal_pow] using this
  have n1 := sq_nonneg ‖pack (v s)‖
  have n2 := sq_nonneg ‖pack (f s)‖
  exact ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)), norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))⟩

#print axioms whole
#print axioms limit
#print axioms product
#print axioms product_is
#print axioms dies
#print axioms lives
end Close
