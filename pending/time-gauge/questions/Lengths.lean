import Zoom

/- The solutions of the energy constraint and of a flow of space that does not commute with it have lengths and angles. One looks at a state through a short mean of the energy motion while the flow brings ever lower energies into view. What is left is a state again, and not only a number. So the solutions form a space of states, and every symmetry that respects both constraints acts on it as a symmetry. -/
namespace Lengths
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory Zoom
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {U V : ℝ → J →ₗᵢ[ℂ] J}

/-- The mean of a change over a time of one. -/
noncomputable def lens (m : Motion V) : J →L[ℂ] J := (total V m.cont 1) ∘L ((V 1).toContinuousLinearMap - 1)

omit [CompleteSpace J] in
theorem lens_at (m : Motion V) (x : J) : lens m x = total V m.cont 1 (V 1 x - x) := rfl

omit [CompleteSpace J] in
theorem total_norm (m : Motion V) (x : J) : ‖total V m.cont 1 x‖ ≤ ‖x‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun r => V r x) (C := ‖x‖) fun r _ => ((V r).norm_map x).le
  simpa using this

omit [CompleteSpace J] in
theorem two (V : ℝ → J →ₗᵢ[ℂ] J) (s : ℝ) (x : J) : ‖V s x - x‖ ≤ 2 * ‖x‖ := (norm_sub_le _ _).trans (by rw [(V s).norm_map]; linarith)

omit [CompleteSpace J] in
theorem lens_norm (m : Motion V) (x : J) : ‖lens m x‖ ≤ 2 * ‖x‖ := (total_norm m _).trans (two V 1 x)

/-- The mean goes together with every symmetry that respects the motion. -/
theorem lens_comm (m : Motion V) (W : J →ₗᵢ[ℂ] J) (hW : ∀ s x, W (V s x) = V s (W x)) (x : J) : lens m (W x) = W (lens m x) := by
  have t : ∀ y, total V m.cont 1 (W y) = W (total V m.cont 1 y) := fun y => by
    rw [total_at, total_at]
    refine Eq.trans ?_ (W.toContinuousLinearMap.intervalIntegral_comp_comm ((m.cont y).intervalIntegrable _ _))
    exact intervalIntegral.integral_congr fun s _ => (hW s y).symm
  rw [lens_at, lens_at, ← hW, ← map_sub, t]

omit [CompleteSpace J] in
/-- Through the mean, a small change looks small. -/
theorem lens_small (m : Motion V) (s : ℝ) (x : J) : ‖lens m (V s x - x)‖ ≤ 4 * |s| * ‖x‖ := by
  have c : ∀ a b : ℝ, V a (V b x) = V b (V a x) := fun a b => by rw [← m.add, ← m.add, add_comm]
  have e : V 1 (V s x - x) - (V s x - x) = V s (V 1 x - x) - (V 1 x - x) := by rw [map_sub, map_sub, c]; abel
  obtain ⟨y, hy⟩ : ∃ y, y = V 1 x - x := ⟨_, rfl⟩
  rw [lens_at, e, ← hy, split m.cont m.add]
  have b : ∀ a : ℝ, ‖∫ r in a..(a + s), V r y‖ ≤ ‖y‖ * |s| := fun a => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + s) (f := fun r => V r y) (C := ‖y‖) fun r _ => ((V r).norm_map y).le
    rwa [add_sub_cancel_left] at this
  have b₀ := b 0
  rw [zero_add] at b₀
  have hy2 : ‖y‖ ≤ 2 * ‖x‖ := by rw [hy]; exact two V 1 x
  have := mul_le_mul_of_nonneg_right hy2 (abs_nonneg s)
  exact (norm_sub_le _ _).trans (by linarith [b 1])

omit [CompleteSpace J] in
/-- Through the mean, the energy operator is bounded. -/
theorem lens_gen (m : Motion V) (y : Dom V) : ‖lens m (gen V y)‖ ≤ 4 * ‖(y : J)‖ := by
  have d : HasDerivAt (fun s => lens m (V s (y : J))) (lens m (-Complex.I • gen V y)) 0 := ((lens m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_gen y)
  have := d.le_of_lip' (C := 4 * ‖(y : J)‖) (by positivity) (Eventually.of_forall fun s => by
    show ‖lens m (V s (y : J)) - lens m (V 0 (y : J))‖ ≤ _
    rw [m.none, ← map_sub, sub_zero, Real.norm_eq_abs]
    exact (lens_small m s (y : J)).trans (le_of_eq (by ring)))
  rw [map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul] at this
  exact this

/-- The mean on the other side of a product. -/
theorem lens_turn (m : Motion V) (x w : J) : ⟪V 2 x, lens m w⟫_ℂ = -⟪lens m x, w⟫_ℂ := by
  have a := (innerSL ℂ (V 2 x)).intervalIntegral_comp_comm ((m.cont (V 1 w - w)).intervalIntegrable (μ := volume) 0 1)
  have b := (innerSL ℂ w).intervalIntegral_comp_comm ((m.cont (V 1 x - x)).intervalIntegrable (μ := volume) 0 1)
  have a' : ⟪V 2 x, lens m w⟫_ℂ = ∫ s in (0 : ℝ)..1, ⟪V 2 x, V s (V 1 w - w)⟫_ℂ := a.symm
  have b' : ⟪w, lens m x⟫_ℂ = ∫ s in (0 : ℝ)..1, ⟪w, V s (V 1 x - x)⟫_ℂ := b.symm
  have c : ⟪lens m x, w⟫_ℂ = ∫ s in (0 : ℝ)..1, ⟪V s (V 1 x - x), w⟫_ℂ := by
    rw [← inner_conj_symm, b', intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun s => inner_conj_symm _ _)
  rw [a', c, ← intervalIntegral.integral_neg]
  have r := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun s => -⟪V s (V 1 x - x), w⟫_ℂ) 1
  rw [sub_self, sub_zero] at r
  rw [← r]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show ⟪V 2 x, V s (V 1 w - w)⟫_ℂ = -⟪V (1 - s) (V 1 x - x), w⟫_ℂ
  have e₁ : ⟪V 2 x, V s (V 1 w)⟫_ℂ = ⟪V (1 - s) x, w⟫_ℂ := by
    rw [← m.add, show (2 : ℝ) = (s + 1) + (1 - s) by ring, m.add, (V (s + 1)).inner_map_map]
  have e₂ : ⟪V 2 x, V s w⟫_ℂ = ⟪V (1 - s) (V 1 x), w⟫_ℂ := by
    rw [show (2 : ℝ) = s + (1 - s + 1) by ring, m.add, (V s).inner_map_map, m.add]
  rw [map_sub, inner_sub_right, map_sub, inner_sub_left, e₁, e₂]; ring

/-! ### The limit is a state -/

/-- What is seen of `d` through the mean at the time `r` of the flow, with the factor. -/
noncomputable def glimpse (U : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V) (r : ℝ) (d : J) : J := ((Real.exp (-(1 / 2 * r)) : ℝ) : ℂ) • lens m (U r d)

omit [CompleteSpace J] in
theorem glimpse_add (m : Motion V) (r : ℝ) (d e : J) : glimpse U m r (d + e) = glimpse U m r d + glimpse U m r e := by
  unfold glimpse; rw [map_add, map_add, smul_add]

omit [CompleteSpace J] in
theorem glimpse_smul (m : Motion V) (r : ℝ) (z : ℂ) (d : J) : glimpse U m r (z • d) = z • glimpse U m r d := by
  unfold glimpse; rw [map_smul, map_smul, smul_comm]

omit [CompleteSpace J] in
theorem vanish (m : Motion V) {d : J} {K : ℝ} (hf : ∀ r, ‖lens m (U r d)‖ ≤ Real.exp r * K) : Tendsto (fun r => glimpse U m r d) atBot (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => Real.exp (1 / 2 * r) * K) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2))).mul_const K
  refine squeeze_zero_norm (fun r => ?_) t
  unfold glimpse
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  calc _ ≤ Real.exp (-(1 / 2 * r)) * (Real.exp r * K) := mul_le_mul_of_nonneg_left (hf r) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The states that leave a state in the limit. -/
def Clear (U : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V) : Submodule ℂ J where
  carrier := {d | d ∈ Dom V ∧ ∃ L, Tendsto (fun r : ℝ => glimpse U m r d) atBot (𝓝 L)}
  zero_mem' := ⟨(Dom V).zero_mem, 0, by simp [glimpse]⟩
  add_mem' := fun ⟨a, L, hL⟩ ⟨b, M, hM⟩ => ⟨(Dom V).add_mem a b, L + M, by simpa only [glimpse_add] using hL.add hM⟩
  smul_mem' z _ := fun ⟨a, L, hL⟩ => ⟨(Dom V).smul_mem z a, z • L, by simpa only [glimpse_smul] using hL.const_smul z⟩

/-- **What is left in the limit.** -/
noncomputable def left (U : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V) : Clear U m →ₗ[ℂ] J where
  toFun d := d.2.2.choose
  map_add' d e := tendsto_nhds_unique (d + e).2.2.choose_spec (by simpa only [Submodule.coe_add, glimpse_add] using d.2.2.choose_spec.add e.2.2.choose_spec)
  map_smul' z d := tendsto_nhds_unique (z • d).2.2.choose_spec (by simpa only [Submodule.coe_smul, glimpse_smul] using d.2.2.choose_spec.const_smul z)

omit [CompleteSpace J] in
theorem left_eq {m : Motion V} {d : Clear U m} {L : J} (h : Tendsto (fun r : ℝ => glimpse U m r d) atBot (𝓝 L)) : left U m d = L := tendsto_nhds_unique d.2.2.choose_spec h

omit [CompleteSpace J] in
theorem left_lim {m : Motion V} (d : Clear U m) : Tendsto (fun r : ℝ => glimpse U m r d) atBot (𝓝 (left U m d)) := d.2.2.choose_spec

omit [CompleteSpace J] in
theorem gone (h : Stretches U V 1) (s : ℝ) (x : J) : Tendsto (fun r : ℝ => glimpse U h.second r (V s x - x)) atBot (𝓝 0) :=
  vanish h.second (K := 4 * |s| * ‖x‖) fun r => by
    rw [map_sub, h.stretch, one_mul]
    refine (lens_small h.second _ _).trans (le_of_eq ?_)
    rw [abs_mul, Real.abs_exp, (U r).norm_map]; ring

omit [CompleteSpace J] in
theorem left_move (h : Stretches U V 1) (s : ℝ) (d : Clear U h.second) : ∃ hd : V s (d : J) ∈ Clear U h.second, left U h.second ⟨_, hd⟩ = left U h.second d := by
  have t : Tendsto (fun r : ℝ => glimpse U h.second r (V s (d : J))) atBot (𝓝 (left U h.second d)) := by
    have := (gone h s d).add (left_lim d)
    simpa only [← glimpse_add, sub_add_cancel, zero_add] using this
  exact ⟨⟨dom_move h.second s d.2.1, _, t⟩, left_eq t⟩

omit [CompleteSpace J] in
theorem left_flow (h : Stretches U V 1) (t : ℝ) (d : Clear U h.second) : ∃ hd : U t (d : J) ∈ Clear U h.second, left U h.second ⟨_, hd⟩ = ((Real.exp (t / 2) : ℝ) : ℂ) • left U h.second d := by
  have e : ∀ r : ℝ, glimpse U h.second r (U t (d : J)) = ((Real.exp (t / 2) : ℝ) : ℂ) • glimpse U h.second (r + t) d := fun r => by
    unfold glimpse
    rw [h.first.add, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  have k : Tendsto (fun r : ℝ => glimpse U h.second r (U t (d : J))) atBot (𝓝 (((Real.exp (t / 2) : ℝ) : ℂ) • left U h.second d)) := by
    simp only [e]
    exact ((left_lim d).comp (tendsto_atBot_add_const_right _ t tendsto_id)).const_smul _
  exact ⟨⟨(flow_gen h t ⟨d, d.2.1⟩).1, _, k⟩, left_eq k⟩

/-- A symmetry that respects both motions does the same to what is left. -/
theorem left_comm (h : Stretches U V 1) (W : J →ₗᵢ[ℂ] J) (hV : ∀ s x, W (V s x) = V s (W x)) (hU : ∀ t x, W (U t x) = U t (W x)) (d : Clear U h.second) :
    ∃ hd : W (d : J) ∈ Clear U h.second, left U h.second ⟨_, hd⟩ = W (left U h.second d) := by
  have e : ∀ r : ℝ, glimpse U h.second r (W (d : J)) = W (glimpse U h.second r d) := fun r => by
    unfold glimpse; rw [← hU, lens_comm _ W hV, map_smul]
  have k : Tendsto (fun r : ℝ => glimpse U h.second r (W (d : J))) atBot (𝓝 (W (left U h.second d))) := by
    simp only [e]; exact (W.continuous.tendsto _).comp (left_lim d)
  have dm : W (d : J) ∈ Dom V := by
    refine ((W.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) (mem_dom.mp d.2.1)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (hV s _).symm
  exact ⟨⟨dm, _, k⟩, left_eq k⟩

omit [CompleteSpace J] in
theorem clear_still (h : Stretches U V 1) : still V ≤ Clear U h.second := fun d hd => by
  have z : ∀ r, lens h.second (U r d) = 0 := fun r => by
    have := h.stretch r (Real.exp (-r) * 1) d
    rw [one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hd] at this
    rw [lens_at, ← this, sub_self, map_zero]
  refine ⟨?_, 0, by simp [glimpse, z]⟩
  rw [mem_dom, funext hd]
  exact differentiableAt_const _

omit [CompleteSpace J] in
theorem clear_change (h : Stretches U V 1) (a : ℝ) (z : Dom V) : V a (z : J) - z ∈ Clear U h.second := ⟨(Dom V).sub_mem (dom_move h.second a z.2) z.2, 0, gone h a z⟩

/-- A set of states with all that never changes and all changes is close to every state. -/
theorem nearly (m : Motion V) {D : Submodule ℂ J} (st : still V ≤ D) (ch : ∀ (a : ℝ) (z : Dom V), V a (z : J) - z ∈ D) : Dense (D : Set J) := by
  let F := D.topologicalClosure
  have cl : IsClosed (F : Set J) := Submodule.isClosed_topologicalClosure _
  have big := changed m cl fun a z => by
    refine m.all.induction_on (p := fun z => V a z - z ∈ F) z (cl.preimage ((V a).continuous.sub continuous_id)) fun z => ?_
    exact Submodule.le_topologicalClosure _ (ch a z)
  have top : F = ⊤ := by
    have : CompleteSpace F := cl.completeSpace_coe
    refine (Submodule.orthogonal_eq_bot_iff (K := F)).mp ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
    have o : x ∈ (still V)ᗮ := ((still V).mem_orthogonal _).mpr fun w hw => (F.mem_orthogonal _).mp hx _ (Submodule.le_topologicalClosure _ (st hw))
    exact inner_self_eq_zero.mp ((F.mem_orthogonal _).mp hx _ (big o))
  exact dense_iff_closure_eq.mpr ((Submodule.topologicalClosure_coe _).symm.trans (by rw [show D.topologicalClosure = ⊤ from top]; rfl))

/-! ### It is not zero -/

/-- The energy of a mean. -/
theorem gen_total (m : Motion V) (x : J) : ∃ hx : total V m.cont 1 x ∈ Dom V, gen V ⟨_, hx⟩ = Complex.I • (V 1 x - x) := by
  refine gen_eq ?_
  have k : (fun s => V s (total V m.cont 1 x)) = fun s => (∫ t in (0 : ℝ)..(1 + s), V t x) - ∫ t in (0 : ℝ)..s, V t x := funext fun s => by
    rw [Solved.moved m.add m.cont, intervalIntegral.integral_interval_sub_left ((m.cont _).intervalIntegrable _ _) ((m.cont _).intervalIntegrable _ _)]
  have d : ∀ b, HasDerivAt (fun b => ∫ t in (0 : ℝ)..b, V t x) (V b x) b := fun b => intervalIntegral.integral_hasDerivAt_right ((m.cont _).intervalIntegrable _ _) (m.cont _).aestronglyMeasurable.stronglyMeasurableAtFilter (m.cont _).continuousAt
  rw [k]
  have d₁ : HasDerivAt (fun s => ∫ t in (0 : ℝ)..(1 + s), V t x) (V 1 x) 0 := by
    have := (d (1 + 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)
    rw [one_smul, add_zero] at this
    exact this
  refine (d₁.sub (d 0)).congr_deriv ?_
  rw [m.none, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

omit [CompleteSpace J] in
/-- With a stretch, a change that is the same after a time of one is zero. -/
theorem no_return (h : Stretches U V 1) {a : ℝ} {z : J} (e : V 1 (V a z - z) = V a z - z) : V a z = z := by
  have n : ∀ n : ℕ, V n (V a z - z) = V a z - z := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, h.second.none]
    | succ n ih => rw [Nat.cast_succ, h.second.add, e, ih]
  have f := (fades h a z (V a z - z)).comp tendsto_natCast_atTop_atTop
  have g : Tendsto (fun _ : ℕ => ⟪V a z - z, V a z - z⟫_ℂ) atTop (𝓝 0) := f.congr fun k => by show ⟪V (k : ℝ) (V a z - z), _⟫_ℂ = _; rw [n]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds g))

/-- There is a state to look from that is itself seen through the mean. -/
theorem ready (h : Stretches U V 1) (moves : ∃ a z, V a z ≠ z) : ∃ (x : J) (u u₁ : Dom V), (u : J) = lens h.second x ∧ (u₁ : J) = gen V u ∧ ∃ a, V a (u : J) ≠ u := by
  obtain ⟨x, hx⟩ : ∃ x : Dom V, V 1 (x : J) ≠ x := by
    by_contra n
    push_neg at n
    obtain ⟨a, z, hz⟩ := moves
    refine hz (no_return h (h.second.all.induction_on (p := fun y => V 1 y = y) (V a z - z) (isClosed_eq (V 1).continuous continuous_id) n))
  obtain ⟨hu, g⟩ := gen_total h.second (V 1 (x : J) - x)
  have d : V 1 (x : J) - x ∈ Dom V := (Dom V).sub_mem (dom_move h.second 1 x.2) x.2
  refine ⟨x, ⟨_, hu⟩, ⟨Complex.I • (V 1 (V 1 (x : J) - x) - (V 1 (x : J) - x)), (Dom V).smul_mem _ ((Dom V).sub_mem (dom_move h.second 1 d) d)⟩, rfl, g.symm, ?_⟩
  by_contra n
  push_neg at n
  obtain ⟨_, g₀⟩ := gen_fixed n
  rw [show gen V ⟨_, hu⟩ = 0 from g₀] at g
  have := (smul_eq_zero.mp g.symm).resolve_left Complex.I_ne_zero
  exact hx (no_return h (sub_eq_zero.mp this))

omit [CompleteSpace J] in
theorem glimpse_cont (h : Stretches U V 1) (w : J) : Continuous fun q => glimpse U h.second q w :=
  (Complex.continuous_ofReal.comp (by fun_prop)).smul ((lens h.second).continuous.comp (h.first.cont _))

omit [CompleteSpace J] in
theorem glimpse_small (h : Stretches U V 1) (y : Dom V) (q : ℝ) : ‖glimpse U h.second q (gen V y)‖ ≤ (2 * ‖gen V y‖ + 4 * ‖(y : J)‖) * Real.exp (-(1 / 2) * |q|) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * ‖gen V y‖ + 4 * ‖(y : J)‖ := ⟨_, rfl⟩
  rw [← hK]
  show ‖((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • lens h.second (U q (gen V y))‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_comm K]
  have a₁ : ‖lens h.second (U q (gen V y))‖ ≤ K := (lens_norm _ _).trans (by rw [(U q).norm_map, hK]; linarith [norm_nonneg (y : J)])
  rcases le_total 0 q with q0 | q0
  · rw [abs_of_nonneg q0, neg_mul]
    exact mul_le_mul_of_nonneg_left a₁ (Real.exp_pos _).le
  · rw [abs_of_nonpos q0]
    obtain ⟨hx, g⟩ := flow_gen h q y
    have e : U q (gen V y) = ((Real.exp q : ℝ) : ℂ) • gen V ⟨_, hx⟩ := by
      rw [g, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
    have a₂ : ‖lens h.second (U q (gen V y))‖ ≤ Real.exp q * K := by
      rw [e, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul_of_nonneg_left ((lens_gen _ _).trans ?_) (Real.exp_pos _).le
      show 4 * ‖U q (y : J)‖ ≤ K
      rw [(U q).norm_map, hK]; linarith [norm_nonneg (gen V y)]
    calc _ ≤ Real.exp (-(1 / 2 * q)) * (Real.exp q * K) := mul_le_mul_of_nonneg_left a₂ (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

omit [CompleteSpace J] in
theorem glimpse_int (h : Stretches U V 1) (y : Dom V) : Integrable fun q => glimpse U h.second q (gen V y) :=
  ((decay (b := 1 / 2) (by norm_num)).const_mul _).mono' (glimpse_cont h _).aestronglyMeasurable (Eventually.of_forall (glimpse_small h y))

/-- The mean of a state over a time of one leaves the same as the state. -/
theorem mean_same (h : Stretches U V 1) (d : J) : Tendsto (fun r : ℝ => glimpse U h.second r (total V h.second.cont 1 d - d)) atBot (𝓝 0) := by
  refine vanish h.second (K := 4 * ‖d‖) fun r => ?_
  let Φ : J →L[ℂ] J := (lens h.second) ∘L (U r).toContinuousLinearMap
  have i : IntervalIntegrable (fun s => V s d - d) volume 0 1 := ((h.second.cont d).sub continuous_const).intervalIntegrable _ _
  have s : total V h.second.cont 1 d - d = ∫ s in (0 : ℝ)..1, (V s d - d) := by
    rw [intervalIntegral.integral_sub ((h.second.cont d).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, one_smul]; rfl
  show ‖Φ (total V h.second.cont 1 d - d)‖ ≤ _
  rw [s, ← Φ.intervalIntegral_comp_comm i]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun s => Φ (V s d - d)) (C := Real.exp r * (4 * ‖d‖)) fun s hs => by
    rw [Set.uIoc_of_le zero_le_one] at hs
    show ‖lens h.second (U r (V s d - d))‖ ≤ _
    rw [map_sub, h.stretch, one_mul]
    refine (lens_small _ _ _).trans ?_
    rw [abs_mul, Real.abs_exp, (U r).norm_map, abs_of_pos hs.1]
    have := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ Real.exp r * (4 * ‖d‖))
    linarith
  simpa using this

/-- What is made from `w` by adding up all later times of the flow, with the factor. -/
noncomputable def later (U : ℝ → J →ₗᵢ[ℂ] J) (w : J) : J := ∫ q in Set.Ioi 0, ((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q w

theorem later_seen (h : Stretches U V 1) (w : J) (r : ℝ) : glimpse U h.second r (later U w) = ∫ q, (Set.Ioi r).indicator (fun q => glimpse U h.second q w) q := by
  let F : ℝ → J := fun q => ((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q w
  have Fc : Continuous F := (Complex.continuous_ofReal.comp (by fun_prop)).smul (h.first.cont _)
  have Fi : IntegrableOn F (Set.Ioi 0) := by
    refine Integrable.mono' (((decay (b := 1 / 2) (by norm_num)).mul_const ‖w‖).integrableOn (s := Set.Ioi 0)) Fc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun q (q0 : 0 < q) => ?_))
    show ‖((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q w‖ ≤ _
    rw [norm_smul, (U q).norm_map, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, abs_of_pos q0, neg_mul]
  let Φ : J →L[ℂ] J := (((Real.exp (-(1 / 2 * r)) : ℝ) : ℂ) • lens h.second) ∘L (U r).toContinuousLinearMap
  have e : glimpse U h.second r (later U w) = ∫ q in Set.Ioi 0, Φ (F q) := (Φ.integral_comp_comm Fi).symm
  rw [e, ← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self (fun q => (Set.Ioi r).indicator (fun q => glimpse U h.second q w) q) r]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  show (Set.Ioi 0).indicator (fun q => Φ (F q)) q = (Set.Ioi r).indicator (fun q => glimpse U h.second q w) (r + q)
  by_cases q0 : 0 < q
  · rw [Set.indicator_of_mem (show q ∈ Set.Ioi 0 from q0), Set.indicator_of_mem (show r + q ∈ Set.Ioi r from lt_add_of_pos_right r q0)]
    show ((Real.exp (-(1 / 2 * r)) : ℝ) : ℂ) • lens h.second (U r (((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q w)) = ((Real.exp (-(1 / 2 * (r + q))) : ℝ) : ℂ) • lens h.second (U (r + q) w)
    rw [map_smul, map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, ← h.first.add]; congr 3; ring
  · rw [Set.indicator_of_notMem (show q ∉ Set.Ioi 0 from q0), Set.indicator_of_notMem (show r + q ∉ Set.Ioi r from fun k => q0 (by simpa using k))]

/-- The sum over all later times of the flow leaves the sum over all times. -/
theorem reaches (h : Stretches U V 1) (y : Dom V) : ∃ d : Clear U h.second, left U h.second d = ∫ q, glimpse U h.second q (gen V y) := by
  have lim : Tendsto (fun r : ℝ => glimpse U h.second r (later U (gen V y))) atBot (𝓝 (∫ q, glimpse U h.second q (gen V y))) := by
    rw [show (fun r : ℝ => glimpse U h.second r (later U (gen V y))) = fun r => ∫ q, (Set.Ioi r).indicator (fun q => glimpse U h.second q (gen V y)) q from funext (later_seen h _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖glimpse U h.second q (gen V y)‖) (Eventually.of_forall fun r => (glimpse_cont h _).aestronglyMeasurable.indicator measurableSet_Ioi) (Eventually.of_forall fun r => Eventually.of_forall fun q => norm_indicator_le_norm_self _ _) (glimpse_int h y).norm (Eventually.of_forall fun q => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot q] with r hr
    rw [Set.indicator_of_mem (show q ∈ Set.Ioi r from hr)]
  have lim' : Tendsto (fun r : ℝ => glimpse U h.second r (total V h.second.cont 1 (later U (gen V y)))) atBot (𝓝 (∫ q, glimpse U h.second q (gen V y))) := by
    have := (mean_same h (later U (gen V y))).add lim
    simpa only [← glimpse_add, sub_add_cancel, zero_add] using this
  exact ⟨⟨_, smooth h.second.add h.second.cont 1 _, _, lim'⟩, left_eq lim'⟩

/-- **Something is left.** -/
theorem left_some (h : Stretches U V 1) (moves : ∃ a z, V a z ≠ z) : left U h.second ≠ 0 := fun zero => by
  obtain ⟨x, u, u₁, hu, h₁, a, ha⟩ := ready h moves
  obtain ⟨s, hs⟩ := meet h h₁ ha
  obtain ⟨hy, gy⟩ := gen_map h.second.add s u₁
  obtain ⟨d, e⟩ := reaches h ⟨_, hy⟩
  have i := glimpse_int h ⟨_, hy⟩
  rw [zero, LinearMap.zero_apply] at e
  refine hs ?_
  rw [← gy]
  have hus : V s (u : J) = lens h.second (V s x) := by
    rw [hu]; exact (lens_comm h.second (V s) (fun t z => by rw [← h.second.add, ← h.second.add, add_comm]) x).symm
  have v : ∀ q, view U (V s (u : J)) q (gen V ⟨_, hy⟩) = -(innerSL ℂ (V 2 (V s x))) (glimpse U h.second q (gen V ⟨_, hy⟩)) := fun q => by
    show _ = -⟪V 2 (V s x), glimpse U h.second q (gen V ⟨_, hy⟩)⟫_ℂ
    unfold view glimpse
    rw [hus, inner_smul_right, lens_turn]; ring
  simp only [v]
  rw [integral_neg, ContinuousLinearMap.integral_comp_comm _ i, ← e, map_zero, neg_zero]

/-! ### The space of solutions -/

/-- **A space of solutions.** `η` takes each state in `D` to a state `η d`. For every `c` the function that takes `d` to the product of `c` and `η d` obeys the energy constraint and the constraint of the flow. Two solutions have the product of `η d` and `η d'`, which is positive for `d = d'`. Every symmetry `W` that respects both motions acts on the solutions as it acts on the states, so it keeps their lengths and angles. -/
structure Space (U V : ℝ → J →ₗᵢ[ℂ] J) (l : ℝ) (D : Submodule ℂ J) (η : D →ₗ[ℂ] J) : Prop where
  energies : D ≤ Dom V
  dense : Dense (D : Set J)
  some : η ≠ 0
  energy : ∀ s (d : D), ∃ hd : V s (d : J) ∈ D, η ⟨_, hd⟩ = η d
  flow : ∀ t (d : D), ∃ hd : U t (d : J) ∈ D, η ⟨_, hd⟩ = ((Real.exp (l * t / 2) : ℝ) : ℂ) • η d
  symmetry : ∀ W : J →ₗᵢ[ℂ] J, (∀ s x, W (V s x) = V s (W x)) → (∀ t x, W (U t x) = U t (W x)) → ∀ d : D, ∃ hd : W (d : J) ∈ D, η ⟨_, hd⟩ = W (η d)

omit [CompleteSpace J] in
/-- Each state `c` that is not at right angles to all solutions gives a state of the universe that obeys both constraints. -/
theorem Space.physical {l : ℝ} {D : Submodule ℂ J} {η : D →ₗ[ℂ] J} (p : Space U V l D η) (c : J) (hc : ∃ d, ⟪c, η d⟫_ℂ ≠ 0) : Physical U V l D ((innerSL ℂ c).toLinearMap ∘ₗ η) where
  energies := p.energies
  dense := p.dense
  some e := by
    obtain ⟨d, hd⟩ := hc
    exact hd (congrArg (fun f : D →ₗ[ℂ] ℂ => f d) e)
  energy s d := by
    obtain ⟨hd, e⟩ := p.energy s d
    exact ⟨hd, by show ⟪c, η ⟨_, hd⟩⟫_ℂ = ⟪c, η d⟫_ℂ; rw [e]⟩
  flow t d := by
    obtain ⟨hd, e⟩ := p.flow t d
    exact ⟨hd, by show ⟪c, η ⟨_, hd⟩⟫_ℂ = _ * ⟪c, η d⟫_ℂ; rw [e, inner_smul_right]⟩

/-- **The solutions of both constraints form a space of states, and in every one of them questions tell time.** Let a flow of space stretch the motion that belongs to the energy constraint, at the rate `l`, and let this motion change some state.
    Then there is a set `D` of states with an energy, close to every state, and a space of solutions `η` on it that is not zero. The solutions have lengths and angles, and every symmetry that respects both motions keeps these. In every state of the universe on `D` that obeys both constraints, almost all questions tell time and law, for ever, and they tell one time. -/
theorem solutions {l : ℝ} (h : Stretches U V l) (moves : ∃ a z, V a z ≠ z) :
    ∃ (D : Submodule ℂ J) (η : D →ₗ[ℂ] J), Space U V l D η ∧ ∀ ψ, Physical U V l D ψ → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells V D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V D.subtypeₗᵢ (q s) (q s')} := by
  -- The flow at the rate one.
  let W : ℝ → J →ₗᵢ[ℂ] J := fun t => U (t / l)
  have g : Stretches W V 1 :=
    { first := { none := fun x => by show U (0 / l) x = x; rw [zero_div, h.first.none]
                 add := fun s t x => by show U ((s + t) / l) x = _; rw [add_div, h.first.add]
                 cont := fun x => (h.first.cont x).comp (by fun_prop) }
      second := h.second, rate := one_ne_zero
      stretch := fun t s x => by show U (t / l) (V s x) = _; rw [h.stretch, mul_div_cancel₀ _ h.rate, one_mul] }
  refine ⟨Clear W g.second, left W g.second, ⟨fun d hd => hd.1, nearly h.second (clear_still g) (clear_change g), left_some g moves, left_move g, fun t d => ?_, fun T hV hU d => left_comm g T hV (fun t x => hU _ x) d⟩, fun ψ p S _ k => ?_⟩
  · obtain ⟨hd, e⟩ := left_flow g (l * t) d
    have k : W (l * t) (d : J) = U t (d : J) := by show U (l * t / l) (d : J) = _; rw [mul_div_cancel_left₀ _ h.rate]
    simp only [k] at hd e
    exact ⟨hd, e⟩
  · obtain ⟨b, z, hz⟩ := h.second.moved moves
    have ne : (⟨V b (z : J) - z, clear_change g b z⟩ : Clear W g.second) ≠ 0 := fun k => hz (Subtype.ext (congrArg (fun d : Clear W g.second => (d : J)) k))
    exact tells h.second p.energies p.dense (clear_still g) (away h ne (a := b) (z := (z : J)) rfl) p.some p.energy k

/-- The same for the energy constraint with one choice of clocks and a flow of space, with any matter. -/
theorem universe_solutions {M : Type*} {L : Set (M → ℝ)} {C : (M → ℝ) → ℝ → J →ₗᵢ[ℂ] J} {φ : ℝ → M → M} {w : ℝ → M → ℝ} (c : Everywhere.Constraints L C) (f : Everywhere.Flow L C φ w U) {N : M → ℝ} (hN : N ∈ L) {l : ℝ} (l0 : l ≠ 0) (h : Everywhere.Scales φ w N l) (moves : ∃ a z, C N a z ≠ z) :
    ∃ (D : Submodule ℂ J) (η : D →ₗ[ℂ] J), Space U (C N) l D η ∧ ∀ ψ, Physical U (C N) l D ψ → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells (C N) D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (C N) D.subtypeₗᵢ (q s) (q s')} :=
  solutions (Everywhere.stretches c f hN l0 h) moves

#print axioms lens_turn
#print axioms left_comm
#print axioms reaches
#print axioms left_some
#print axioms Space.physical
#print axioms solutions
#print axioms universe_solutions
end Lengths
