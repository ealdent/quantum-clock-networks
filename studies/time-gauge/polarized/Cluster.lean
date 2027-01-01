import Crest

/- **Waves that are close together are enough.** Take a vector that has nothing in common with any state whose waves lie close to each other, far to the right. Then it is zero. -/
namespace Cluster
open Swaps Mirror Weave Entries Relations Conjugate Nearby Shift Halfplane Glide Evolve Faithful
open Filter Topology Metric Set
open scoped ComplexConjugate InnerProductSpace

/-- A family of vectors whose overlaps with the states of finitely many waves are smooth, and that is bounded near every point, has smooth overlaps with every vector. -/
theorem weak {D : Set ℂ} {U : ℂ → Space} (hq : ∀ q : Waves, DifferentiableOn ℂ (fun k => ⟪into q, U k⟫_ℂ) D) (b : ∀ z ∈ D, ∃ ρ > 0, ∃ C, 0 ≤ C ∧ closedBall z ρ ⊆ D ∧ ∀ w ∈ closedBall z ρ, ‖U w‖ ≤ C) (x : Space) :
    DifferentiableOn ℂ (fun k => ⟪x, U k⟫_ℂ) D := fun z hz => by
  obtain ⟨ρ, r0, C, C0, inside, hC⟩ := b z hz
  refine (Ends.limit (R := ρ) r0 fun ε e0 => ?_).differentiableWithinAt
  obtain ⟨q, hq'⟩ := Metric.denseRange_iff.mp into_dense x (ε / (C + 1)) (by positivity)
  refine ⟨fun w => ⟪into q, U w⟫_ℂ, (hq q).mono inside, fun w hw => ?_⟩
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [dist_eq_norm] at hq'
  calc _ ≤ ε / (C + 1) * (C + 1) := mul_le_mul hq'.le ((hC w hw).trans (by linarith)) (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

/-- The same for a family whose length is continuous. -/
theorem weak_continuous {D : Set ℂ} (o : IsOpen D) {U : ℂ → Space} (hq : ∀ q : Waves, DifferentiableOn ℂ (fun k => ⟪into q, U k⟫_ℂ) D) (c : ContinuousOn (fun k => ‖U k‖) D) (x : Space) :
    DifferentiableOn ℂ (fun k => ⟪x, U k⟫_ℂ) D := weak hq (fun z hz => by
  obtain ⟨ρ, r0, hr⟩ := Metric.isOpen_iff.mp o z hz
  have inside : closedBall z (ρ / 2) ⊆ D := (closedBall_subset_ball (by linarith)).trans hr
  obtain ⟨C, hC⟩ := (isCompact_closedBall z (ρ / 2)).exists_bound_of_continuousOn (c.mono inside)
  refine ⟨ρ / 2, half_pos r0, max C 0, le_max_right _ _, inside, fun w hw => ?_⟩
  have := hC w hw
  rw [norm_norm] at this
  exact this.trans (le_max_left _ _)) x

/-- **To move a state to the right does not make it longer.** -/
theorem slide_short (k : Ahead) (q : Waves) : ‖slide k q‖ ≤ ‖q‖ := by
  have e : slide k q = pass k.1.im (slide (ahead k.1.re k.2) q) := by
    have := slide_add (later k.1.im) (ahead k.1.re k.2) q
    refine Eq.trans ?_ this.symm
    congr 2
    exact Subtype.ext (Complex.re_add_im k.1).symm
  rw [e, LinearIsometry.norm_map]
  exact shorter _ q

/-- **The overlap with a moved state is smooth in the move**, for every vector. -/
theorem flow_smooth (x : Space) (q : Waves) : DifferentiableOn ℂ (fun k => ⟪x, into (go k q)⟫_ℂ) right := by
  refine weak (fun p => ?_) (fun z hz => ?_) x
  · exact (product_smooth (back p) q).congr fun k _ => into.inner_map_map _ _
  · obtain ⟨ρ, r0, hr⟩ := Metric.isOpen_iff.mp right_open z hz
    have inside : closedBall z (ρ / 2) ⊆ right := (closedBall_subset_ball (by linarith)).trans hr
    refine ⟨ρ / 2, half_pos r0, ‖q‖, norm_nonneg _, inside, fun w hw => ?_⟩
    rw [go_eq (le_of_lt (inside hw)), into.norm_map]
    exact slide_short _ q

/-- A point between `K` and `K + z`: for `k = 1` it is `K + z`, and it goes to `K` for large `k`. -/
noncomputable def close (K : ℝ) (z : Right) (k : ℂ) : Right := if h : 1 / 2 < (K + 2 / (1 + k) * z.1).re then ⟨_, h⟩ else z

theorem small {k : ℂ} (hk : k ∈ right) : ‖2 / (1 + k)‖ ≤ 2 := by
  have h : 0 < k.re := hk
  have r : 1 ≤ ‖1 + k‖ := le_trans (by rw [Complex.add_re, Complex.one_re]; linarith) (Complex.re_le_norm (1 + k))
  rw [norm_div, Complex.norm_ofNat]
  exact div_le_self (by norm_num) r

theorem ne {k : ℂ} (hk : k ∈ right) : 1 + k ≠ 0 := fun e => by
  have h : 0 < k.re := hk
  have := congrArg Complex.re e
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
  linarith

theorem close_eq {K : ℝ} {z : Right} (hK : 2 * ‖z.1‖ + 1 < K) {k : ℂ} (hk : k ∈ right) : (close K z k).1 = K + 2 / (1 + k) * z.1 := by
  have h : 1 / 2 < (K + 2 / (1 + k) * z.1).re := by
    have : ‖2 / (1 + k) * z.1‖ ≤ 2 * ‖z.1‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (small hk) (norm_nonneg _)
    have := (abs_le.mp (Complex.abs_re_le_norm (2 / (1 + k) * z.1))).1
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  rw [close, dif_pos h]

/-- The word with its points moved in this way. -/
noncomputable def closer (K : ℝ) (k : ℂ) (w : Word Place) : Word Place := w.map fun l => ((close K l.1.1 k, l.1.2), l.2)

theorem closer_smooth : DifferentiableOn ℂ (fun k => (2 : ℂ) / (1 + k)) right := fun _ hk =>
  ((differentiableAt_const _).div ((differentiableAt_const _).add differentiableAt_id) (ne hk)).differentiableWithinAt

variable {K : ℝ} {w : Word Place}

theorem closer_fine (hK : ∀ l ∈ w, 2 * ‖l.1.1.1‖ + 1 < K) : Fine fun k => word (closer K k w) := by
  induction w with
  | nil => exact Fine.bare
  | cons p r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    simp only [closer, List.map_cons, ← put_word]
    refine (ih fun l hl => hK l (List.mem_cons_of_mem _ hl)).put ?_ a b
    exact ((differentiableOn_const _).add (closer_smooth.mul (differentiableOn_const _))).congr fun k hk => close_eq (hK _ List.mem_cons_self) hk

theorem closer_even (hK : ∀ l ∈ w, 2 * ‖l.1.1.1‖ + 1 < K) : Smooth fun k : right => word (closer K k.1 w) := by
  induction w with
  | nil => exact Smooth.bare
  | cons p r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    simp only [closer, List.map_cons, ← put_word]
    refine (ih fun l hl => hK l (List.mem_cons_of_mem _ hl)).put (continuous_induced_rng.mpr ?_) a b
    have c : ContinuousOn (fun k : ℂ => (K : ℂ) + 2 / (1 + k) * z.1) right := (continuousOn_const.add (closer_smooth.continuousOn.mul continuousOn_const))
    exact (continuousOn_iff_continuous_restrict.mp c).congr fun k => (close_eq (hK _ List.mem_cons_self) k.2).symm

theorem closer_overlap (hK : ∀ l ∈ w, 2 * ‖l.1.1.1‖ + 1 < K) (x : Space) : DifferentiableOn ℂ (fun k => ⟪x, into (state (word (closer K k w)) : Waves)⟫_ℂ) right := by
  refine weak_continuous right_open (fun q => ?_) ?_ x
  · obtain ⟨s, hs⟩ := state_surjective (back q)
    have : ∀ s : Acts, DifferentiableOn ℂ (fun k => meet s (word (closer K k w))) right := fun s => by
      induction s using every with
      | zero => simp only [map_zero, LinearMap.zero_apply]; exact differentiableOn_const _
      | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact hx.add hy
      | mul k x hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact hx.const_mul k
      | one u => exact Fine.meet u (closer_fine hK)
    refine (this s).congr fun k _ => ?_
    refine (into.inner_map_map _ _).trans ?_
    show product (back q) (state (word (closer K k w))) = _
    rw [← hs]
    rfl
  · have e := closer_even hK
    have c : Continuous fun k : right => (meet (bar facing (word (closer K k.1 w))) (word (closer K k.1 w))).re := Complex.continuous_re.comp (e.bar.meet e)
    rw [continuousOn_iff_continuous_restrict]
    refine (c.sqrt).congr fun k => ?_
    show _ = ‖into (state (word (closer K k.1 w)) : Waves)‖
    rw [into.norm_map, @norm_eq_sqrt_re_inner ℂ]
    rfl

/-- **Waves that are close together are enough.** Let `x` have nothing in common with the states whose points all lie within `δ` of a real number `y`, however large `y` is. Then `x` is zero. -/
theorem cluster {x : Space} {δ : ℝ} (d0 : 0 < δ) (L : ℝ) (h : ∀ (y : ℝ) (w : Word Place), L < y → (∀ l ∈ w, ‖l.1.1.1 - y‖ < δ) → ⟪x, into (state (word w) : Waves)⟫_ℂ = 0) : x = 0 := by
  have convex : IsPreconnected right := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  -- far to the right the points may be anywhere
  have one : ∀ w : Word Place, ∃ M : ℝ, 0 < M ∧ ∀ K (hK : M < K), ⟪x, into (go K (state (word w)) : Waves)⟫_ℂ = 0 := fun w => by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ l ∈ w, ‖l.1.1.1‖ ≤ M := by
      induction w with
      | nil => exact ⟨0, by simp⟩
      | cons p r ih =>
        obtain ⟨M, hM⟩ := ih
        exact ⟨max M ‖p.1.1.1‖, fun l hl => (List.mem_cons.mp hl).elim (fun e => e ▸ le_max_right _ _) fun m => (hM l m).trans (le_max_left _ _)⟩
    refine ⟨2 * |M| + 1 + |L|, by positivity, fun K hK => ?_⟩
    have M1 := le_abs_self M
    have L1 := le_abs_self L
    have M0 := abs_nonneg M
    have L0 := abs_nonneg L
    have hK' : ∀ l ∈ w, 2 * ‖l.1.1.1‖ + 1 < K := fun l hl => by linarith [hM l hl]
    have s := closer_overlap hK' x
    have near : ∀ᶠ k in 𝓝 (((2 * (|M| + 1) / δ + 1 : ℝ)) : ℂ), ⟪x, into (state (word (closer K k w)) : Waves)⟫_ℂ = 0 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 2 * (|M| + 1) / δ < (((2 * (|M| + 1) / δ + 1 : ℝ)) : ℂ).re by rw [Complex.ofReal_re]; linarith)] with k hk
      have k1 : 2 * (|M| + 1) / δ < k.re := hk
      have k0 : k ∈ right := show 0 < k.re from lt_trans (by positivity) k1
      refine h K _ (by linarith) fun l hl => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      show ‖(close K p.1.1 k).1 - K‖ < δ
      rw [close_eq (hK' p hp) k0, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_ofNat]
      have r : k.re < ‖1 + k‖ := lt_of_lt_of_le (by rw [Complex.add_re, Complex.one_re]; linarith) (Complex.re_le_norm (1 + k))
      have r0 : 0 < ‖1 + k‖ := lt_trans k0 r
      rw [div_mul_eq_mul_div, div_lt_iff₀ r0]
      have : 2 * (|M| + 1) < k.re * δ := (div_lt_iff₀ d0).mp k1
      nlinarith [hM p hp]
    have z := (s.analyticOnNhd right_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero convex (show 0 < (((2 * (|M| + 1) / δ + 1 : ℝ)) : ℂ).re by rw [Complex.ofReal_re]; positivity) near (show (1 : ℂ) ∈ right by simp [right])
    have K0 : (0 : ℝ) ≤ (K : ℂ).re := by rw [Complex.ofReal_re]; linarith
    have e : go K (state (word w)) = state (word (closer K 1 w)) := by
      rw [go_eq K0, move_state, shift_word]
      refine congrArg (fun v => state (word v)) (List.map_congr_left fun l hl => ?_)
      refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
      show l.1.1.1 + (K : ℂ) = (close K l.1.1 1).1
      rw [close_eq (hK' l hl) (show (1 : ℂ) ∈ right by simp [right])]
      norm_num
      ring
    rw [e]
    exact z
  -- also close to the edge
  have two : ∀ w : Word Place, ∀ k ∈ right, ⟪x, into (go k (state (word w)) : Waves)⟫_ℂ = 0 := fun w => by
    obtain ⟨M, M0, hM⟩ := one w
    refine ((flow_smooth x (state (word w))).analyticOnNhd right_open).eqOn_zero_of_preconnected_of_frequently_eq_zero convex (z₀ := ((M + 1 : ℝ) : ℂ)) (show 0 < ((M + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith) ?_
    have t : Tendsto (fun r : ℝ => ((M + 1 + r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] ((M + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => ((M + 1 + r : ℝ) : ℂ) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have r0 : 0 < r := hr
        exact fun e => by have := Complex.ofReal_injective e; linarith
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have r0 : 0 < r := hr
    exact hM _ (by linarith)
  -- every state
  have words : ∀ w : Word Place, ⟪x, into (state (word w) : Waves)⟫_ℂ = 0 := fun w => by
    obtain ⟨δ, d0, hδ⟩ := shrunk_word w
    obtain ⟨w', hw'⟩ := hδ δ d0.le le_rfl
    have : go δ (state (word w')) = state (word w) := by
      rw [go_eq (show (0 : ℝ) ≤ (δ : ℂ).re by rw [Complex.ofReal_re]; exact d0.le), move_state, shift_word]
      exact congrArg (fun v => state (word v)) hw'
    rw [← this]
    exact two w' δ (show 0 < (δ : ℂ).re by rw [Complex.ofReal_re]; exact d0)
  have all : ∀ q : Waves, ⟪x, into q⟫_ℂ = 0 := fun q => by
    obtain ⟨s, rfl⟩ := state_surjective q
    induction s using every with
    | zero => rw [map_zero]; exact (congrArg _ (map_zero into)).trans (inner_zero_right _)
    | add a b ha hb => rw [map_add]; exact (congrArg _ (map_add into _ _)).trans ((inner_add_right _ _ _).trans (by rw [ha, hb, add_zero]))
    | mul k a ha => rw [map_smul]; exact (congrArg _ (map_smul into _ _)).trans ((inner_smul_right _ _ _).trans (by rw [ha, mul_zero]))
    | one w => exact words w
  have f : (fun v => ⟪x, v⟫_ℂ) = fun _ => 0 := into_dense.equalizer (by fun_prop) continuous_const (funext all)
  exact inner_self_eq_zero.mp (congrFun f x)

#print axioms weak
#print axioms weak_continuous
#print axioms slide_short
#print axioms flow_smooth
#print axioms small
#print axioms ne
#print axioms close_eq
#print axioms closer_smooth
#print axioms closer_fine
#print axioms closer_even
#print axioms closer_overlap
#print axioms cluster
end Cluster
