import Firm

/- **The geometry over stretches of time.** The products of the metric are added up over their instants, with any weights that can be integrated. At large scales the result on states with a definite geometry is the same state, a little damped, times the number that the classical geometry gives. So every observable that is built in this way from the metric is sharp there. -/
namespace Weighed
open Swaps Mirror Weave Entries Relations Conjugate Shift Nearby Upright Glide Evolve Faithful Metric Crest Gathered Crossed Words Reversed Large Firm
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

section limit
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {W : ℝ → α → E} {D : α → ℝ}

/-- **Vectors that become orthogonal add up to nothing.** The vectors depend on an instant and on the scale. Two of them at different instants become orthogonal at large scales. Then their sum over all instants goes to zero, although each of them may keep its length. -/
theorem fades (Di : Integrable D ν) (meas : ∀ c, AEStronglyMeasurable (W c) ν) (bd : ∀ᶠ c in atTop, ∀ t, ‖W c t‖ ≤ D t) (apart : ∀ᵐ t ∂ν, ∀ᵐ t' ∂ν, Tendsto (fun c => ⟪W c t, W c t'⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun c => ∫ t, W c t ∂ν) atTop (𝓝 0) := by
  let I : ℝ → E := fun c => ∫ t, W c t ∂ν
  have int : ∀ᶠ c in atTop, Integrable (W c) ν := bd.mono fun c hc => Di.mono' (meas c) (Eventually.of_forall hc)
  have Ib : ∀ᶠ c in atTop, ‖I c‖ ≤ ∫ t, D t ∂ν := bd.mono fun c hc => norm_integral_le_of_norm_le Di (Eventually.of_forall hc)
  have one : ∀ᵐ t ∂ν, Tendsto (fun c => ⟪W c t, I c⟫_ℂ) atTop (𝓝 0) := by
    filter_upwards [apart] with t ht
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atTop) (F := fun c t' => ⟪W c t, W c t'⟫_ℂ) (f := fun _ => 0) (fun t' => D t * D t') (Eventually.of_forall fun c => aestronglyMeasurable_const.inner (meas c)) (bd.mono fun c hc => Eventually.of_forall fun t' => (norm_inner_le_norm _ _).trans (mul_le_mul (hc t) (hc t') (norm_nonneg _) ((norm_nonneg _).trans (hc t)))) (Di.const_mul _) ht
    rw [integral_zero] at this
    refine this.congr' (int.mono fun c hc => ?_)
    exact integral_inner hc _
  have two : Tendsto (fun c => ⟪I c, I c⟫_ℂ) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atTop) (F := fun c t => ⟪I c, W c t⟫_ℂ) (f := fun _ => 0) (fun t => (∫ t, D t ∂ν) * D t) (Eventually.of_forall fun c => aestronglyMeasurable_const.inner (meas c)) ((bd.and Ib).mono fun c hc => Eventually.of_forall fun t => (norm_inner_le_norm _ _).trans (mul_le_mul hc.2 (hc.1 t) (norm_nonneg _) ((norm_nonneg _).trans hc.2))) (Di.const_mul _) (by
      filter_upwards [one] with t ht
      have := (Complex.continuous_conj.tendsto _).comp ht
      rw [map_zero] at this
      exact this.congr fun c => inner_conj_symm _ _)
    rw [integral_zero] at this
    refine this.congr' (int.mono fun c hc => ?_)
    exact integral_inner hc _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have three := (Real.continuous_sqrt.tendsto _).comp two.norm
  rw [norm_zero, Real.sqrt_zero] at three
  refine three.congr fun c => ?_
  rw [Function.comp_apply, inner_self_eq_norm_sq_to_K, norm_pow]
  simp [I]
end limit

section even
variable {X : Type*} {E : Type*} [NormedAddCommGroup E]

/-- A bound for every choice that depends on the scale is a bound for all choices at once. -/
theorem even [Inhabited X] {f : ℝ → X → E} {e : ℝ → ℝ} (h : ∀ x : ℝ → X, (fun c => f c (x c)) =O[atTop] e) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in atTop, ∀ x, ‖f c x‖ ≤ C * ‖e c‖ := by
  classical
  let Bad : ℝ → ℕ → Prop := fun c k => ∃ x, k * ‖e c‖ < ‖f c x‖
  let k : ℝ → ℕ := fun c => Nat.findGreatest (Bad c) ⌊c⌋₊
  let x : ℝ → X := fun c => if h : Bad c (k c) then h.choose else default
  obtain ⟨K, hK⟩ := (h x).bound
  refine ⟨(⌈K⌉₊ + 1 : ℕ), by positivity, ?_⟩
  filter_upwards [hK, eventually_ge_atTop ((⌈K⌉₊ + 1 : ℕ) : ℝ)] with c h1 h2
  by_contra bad
  push_neg at bad
  have b : Bad c (⌈K⌉₊ + 1) := bad
  have le : ⌈K⌉₊ + 1 ≤ ⌊c⌋₊ := Nat.le_floor h2
  have g : Bad c (k c) := Nat.findGreatest_spec le b
  have ge : ⌈K⌉₊ + 1 ≤ k c := Nat.le_findGreatest le b
  have hx : x c = g.choose := dif_pos g
  have := g.choose_spec
  rw [← hx] at this
  have t : K ≤ k c := (Nat.le_ceil K).trans (by exact_mod_cast (Nat.le_succ _).trans ge)
  have := mul_le_mul_of_nonneg_right t (norm_nonneg (e c))
  linarith
end even

section follow
variable {X : Type*} [TopologicalSpace X]

theorem smooth_shift {s : X → Acts} (h : Smooth s) (k : Ahead) : Smooth fun t => shift k (s t) := by
  induction h with
  | bare => simpa only [shift_bare] using Smooth.bare
  | put hz c d _ ih =>
    simp only [shift_put]
    exact ih.put (Continuous.subtype_mk ((continuous_subtype_val.comp hz).add continuous_const) _) c d
  | zero => simpa only [map_zero] using Smooth.zero
  | add _ _ h h' => simpa only [map_add] using h.add h'
  | smul hk _ h => simpa only [map_smul] using h.smul hk

/-- The vectors depend smoothly on a point of the space. -/
def Follows (v : X → Waves) : Prop := ∃ s : X → Acts, Smooth s ∧ ∀ t, v t = state (s t)

theorem Follows.const (q : Waves) : Follows fun _ : X => q := by
  obtain ⟨s, hs⟩ := state_surjective q
  exact ⟨fun _ => s, acts_still s, fun _ => hs.symm⟩

theorem Follows.add {v w : X → Waves} (h : Follows v) (h' : Follows w) : Follows fun t => v t + w t := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨s', hs', e'⟩ := h'
  exact ⟨_, hs.add hs', fun t => by beta_reduce; rw [e, e']; exact (map_add state _ _).symm⟩

theorem Follows.create {v : X → Waves} (h : Follows v) {z : X → Right} (hz : Continuous z) (a b : Bool) : Follows fun t => create a b (z t) (v t) := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨_, hs.put hz a b, fun t => by beta_reduce; rw [e]; rfl⟩

theorem Follows.remove {v : X → Waves} (h : Follows v) {y : X → Right} (hy : Continuous y) (a b : Bool) : Follows fun t => remove a b (y t) (v t) := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨_, hs.wipe a b hy, fun t => by beta_reduce; rw [e]; rfl⟩

theorem Follows.slide {v : X → Waves} (h : Follows v) (k : Ahead) : Follows fun t => slide k (v t) := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨_, smooth_shift hs k, fun t => by beta_reduce; rw [e]; rfl⟩

theorem Follows.continuous {v : X → Waves} (h : Follows v) : Continuous fun t => into (v t) := by
  obtain ⟨s, hs, e⟩ := h
  simp only [e]
  exact state_continuous hs

variable {r : ℝ}

theorem post_continuous {ρ : ℝ} (h : 1 / 2 < ρ) {t : X → ℝ} (ht : Continuous t) : Continuous fun x => post h (t x) := Continuous.subtype_mk (((Complex.continuous_ofReal.comp ht).mul continuous_const).add continuous_const) _

theorem Follows.between {v : X → Waves} (h : Follows v) (hr : 1 / 2 < r) {t : X → ℝ} (ht : Continuous t) (a b : Bool) : Follows fun x => between hr (t x) a b (v x) := by
  simp only [between_eq, Fintype.sum_bool]
  have go := fun d => (((h.remove (post_continuous hr ht) b d).slide (ahead r (by linarith))).slide (ahead r (by linarith))).create (post_continuous hr ht.neg) a d
  exact (go true).add (go false)
end follow

variable {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ} {r : ℝ}

theorem meters_append (hr : 1 / 2 < r) (c : ℝ) (l l' : List ((Bool × Bool) × ℝ)) (u : Waves) : meters hr c (l ++ l') u = meters hr c l (meters hr c l' u) := List.foldr_append ..

theorem meters_symm (hr : 1 / 2 < r) (c : ℝ) (l : List ((Bool × Bool) × ℝ)) (v u : Waves) : ⟪meters hr c l v, u⟫_ℂ = ⟪v, meters hr c l.reverse u⟫_ℂ := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, meters_append]
    exact (between_symm hr _ _ _ _ _).trans (ih _)

/-- What the classical geometry gives for a product. -/
noncomputable def value (μ : Bool → Bool → ℝ → ℂ) (l : List ((Bool × Bool) × ℝ)) : ℂ := (l.map fun x => shaped μ x.1.1 x.1.2 x.2).prod

theorem value_conj (H : Solid S μ) (hr : 1 / 2 < r) (l : List ((Bool × Bool) × ℝ)) : conj (value μ l) = value μ l := by
  induction l with
  | nil => exact map_one _
  | cons x l ih => rw [value, List.map_cons, List.prod_cons, map_mul, H.shaped_real hr]; exact congrArg _ ih

theorem damp_over (H : Solid S μ) (κ κ' : ℝ) {k : ℝ} (hk : 0 ≤ k) : ∀ᶠ c in atTop, ⟪S c (κ' + k), S c κ⟫_ℂ = ⟪S c κ', S c (κ + k)⟫_ℂ := by
  filter_upwards [H.slid κ hk, H.slid κ' hk] with c h1 h2
  have b1 : (ahead k hk).bar = ahead k hk := ahead_bar _
  rw [← h1, ← h2, slide_inner, b1]

/-- **What is left over at different instants is orthogonal at large scales.** -/
theorem apart (H : Solid S μ) (hr : 1 / 2 < r) (κ : ℝ) (l l' : List ((Bool × Bool) × ℝ)) (nd : ((l ++ l').map Prod.snd).Nodup) :
    (fun c => ⟪meters hr c l (S c κ) - value μ l • S c (κ + 2 * r * l.length), meters hr c l' (S c κ) - value μ l' • S c (κ + 2 * r * l'.length)⟫_ℂ) =o[atTop] fun c => size S c ^ 2 := by
  rw [List.map_append, List.nodup_append] at nd
  obtain ⟨n1, n2, n3⟩ := nd
  have r0 : 0 ≤ r := by linarith
  have L0 : 0 ≤ 2 * r * l.length := by positivity
  have L1 : 0 ≤ 2 * r * l'.length := by positivity
  have k1 := H.meets hr (l.reverse ++ l') (by
    rw [List.map_append, List.nodup_append, List.map_reverse, List.nodup_reverse]
    exact ⟨n1, n2, fun a ha => n3 a (List.mem_reverse.mp ha)⟩) [] (by simp) κ κ
  have k2 := H.meets hr l n1 [] (by simp) κ (κ + 2 * r * l'.length)
  have k3 := H.meets hr l' n2 [] (by simp) κ (κ + 2 * r * l.length)
  simp only [List.map_nil, List.prod_nil, one_mul] at k1 k2 k3
  have v1 : ((l.reverse ++ l').map fun x => shaped μ x.1.1 x.1.2 x.2).prod = value μ l * value μ l' := by
    rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse]
    rfl
  rw [v1, List.length_append, List.length_reverse] at k1
  have k2' : (fun c => ⟪meters hr c l (S c κ), S c (κ + 2 * r * l'.length)⟫_ℂ - value μ l * ⟪S c κ, S c (κ + 2 * r * l'.length + 2 * r * l.length)⟫_ℂ) =o[atTop] fun c => size S c ^ 2 := by
    refine IsLittleO.of_norm_left (k2.norm_left.congr_left fun c => ?_)
    rw [← RCLike.norm_conj, map_sub, map_mul, inner_conj_symm, inner_conj_symm]
    exact congrArg (fun x => ‖_ - x * _‖) (value_conj H hr l)
  refine ((k1.sub (k2'.const_mul_left (value μ l'))).sub (k3.const_mul_left (value μ l))).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [damp_over H κ κ (k := 2 * r * l.length + 2 * r * l'.length) (by linarith), damp_over H κ (κ + 2 * r * l.length) L1] with c h1 h2
  have e1 : κ + 2 * r * ((l.length + l'.length : ℕ) : ℝ) = κ + (2 * r * l.length + 2 * r * l'.length) := by push_cast; ring
  have e2 : κ + 2 * r * l'.length + 2 * r * l.length = κ + (2 * r * l.length + 2 * r * l'.length) := by ring
  have e3 : κ + 2 * r * l.length + 2 * r * l'.length = κ + (2 * r * l.length + 2 * r * l'.length) := by ring
  rw [e3] at h2
  rw [e1, e2, e3, meters_append, ← meters_symm, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, value_conj H hr, ← h2, h1]
  simp only [makes, List.foldr_nil, value]
  ring

variable {n : ℕ}

/-- The product with the indices `B` at the instants `t`, in the order `ord`. -/
def entries (ord : List (Fin n)) (B : Fin n → Bool × Bool) (t : Fin n → ℝ) : List ((Bool × Bool) × ℝ) := ord.map fun i => (B i, t i)

theorem entries_tame {q : ℝ → Waves} {e : ℝ → ℝ} (h : Tame e q) (hr : 1 / 2 < r) (ord : List (Fin n)) (B : Fin n → Bool × Bool) (t : ℝ → Fin n → ℝ) : Tame e fun c => meters hr c (entries ord B (t c)) (q c) := by
  induction ord with
  | nil => exact h
  | cons i ord ih => exact between_tame ih hr (fun c => c * t c i) (B i).1 (B i).2

theorem entries_continuous (hr : 1 / 2 < r) (ord : List (Fin n)) (B : Fin n → Bool × Bool) (c : ℝ) (u : Waves) : Continuous fun t : Fin n → ℝ => into (meters hr c (entries ord B t) u) := by
  refine Follows.continuous ?_
  induction ord with
  | nil => exact Follows.const u
  | cons i ord ih =>
    have ci : Continuous fun t : Fin n → ℝ => c * t i := continuous_const.mul (continuous_apply i)
    exact ih.between hr ci (B i).1 (B i).2

theorem value_continuous (cont : ∀ a b, Continuous (μ a b)) (ord : List (Fin n)) (B : Fin n → Bool × Bool) : Continuous fun t : Fin n → ℝ => value μ (entries ord B t) := by
  have s : ∀ a b, Continuous (shaped μ a b) := fun a b => continuous_finset_sum _ fun d _ => (Complex.continuous_conj.comp (cont a d)).mul (cont b d)
  induction ord with
  | nil => exact continuous_const
  | cons i ord ih =>
    have : (fun t : Fin n → ℝ => value μ (entries (i :: ord) B t)) = fun t => shaped μ (B i).1 (B i).2 (t i) * value μ (entries ord B t) := funext fun t => by simp [value, entries]
    have f : Continuous fun t : Fin n → ℝ => shaped μ (B i).1 (B i).2 (t i) := (s (B i).1 (B i).2).comp (continuous_apply i)
    rw [this]
    exact f.mul ih

theorem value_bounded {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (ord : List (Fin n)) (B : Fin n → Bool × Bool) (t : Fin n → ℝ) : ‖value μ (entries ord B t)‖ ≤ (2 * K ^ 2) ^ ord.length := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bd true true 0)
  have s : ∀ a b τ, ‖shaped μ a b τ‖ ≤ 2 * K ^ 2 := fun a b τ => by
    rw [shaped, Fintype.sum_bool]
    have one : ∀ d, ‖conj (μ a d τ) * μ b d τ‖ ≤ K ^ 2 := fun d => by
      rw [norm_mul, RCLike.norm_conj, pow_two]
      exact mul_le_mul (bd _ _ _) (bd _ _ _) (norm_nonneg _) K0
    linarith [norm_add_le (conj (μ a true τ) * μ b true τ) (conj (μ a false τ) * μ b false τ), one true, one false]
  induction ord with
  | nil => simp [value, entries]
  | cons i ord ih =>
    have : value μ (entries (i :: ord) B t) = shaped μ (B i).1 (B i).2 (t i) * value μ (entries ord B t) := by simp [value, entries]
    rw [this, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (s _ _ _) ih (norm_nonneg _) (by positivity)

/-- Instants that depend on a label. Two of them, for the same label or for two labels, agree only by an exception that does not count. -/
def Free {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (T : Ω → Fin n → ℝ) : Prop := (∀ᵐ ω ∂ν, Function.Injective (T ω)) ∧ ∀ᵐ ω ∂ν, ∀ᵐ ω' ∂ν, ∀ i j, T ω i ≠ T ω' j

/-- **At large scales every observable that is built from the metric is sharp.** The state belongs to the scale `c` and has a definite geometry in the sense of `Solid`. A product of `n` metric entries at the instants `c t₁, …, c tₙ` is multiplied by a weight `G` and added up over all choices of the entries and over a label `ω`, on which the instants and the weight may depend in any way. The label can be the instants themselves. The weight is any function that can be integrated. Compared with the length of the state, the result differs from a number times the damped state by an amount that goes to zero for large `c`. The number is what the classical geometry gives for the same observable. -/
theorem weighed {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {T : Ω → Fin n → ℝ} (Tm : AEStronglyMeasurable T ν) (free : Free ν T) (H : Solid S μ) (hr : 1 / 2 < r) (cont : ∀ a b, Continuous (μ a b)) {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (ord : List (Fin n)) (nd : ord.Nodup) (G : Ω → (Fin n → Bool × Bool) → ℂ) (Gi : ∀ B, Integrable (fun t => G t B) ν) (κ : ℝ) :
    (fun c => (∫ t, ∑ B, G t B • into (meters hr c (entries ord B (T t)) (S c κ)) ∂ν) - (∫ t, ∑ B, G t B * value μ (entries ord B (T t)) ∂ν) • into (S c (κ + 2 * r * ord.length))) =o[atTop] size S := by
  have len : ∀ B t, (entries ord B t).length = ord.length := fun B t => List.length_map _
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bd true true 0)
  -- bounds that hold for all instants at once
  choose C C0 hC using fun B => even (f := fun c t => meters hr c (entries ord B t) (S c κ)) fun t => entries_tame (H.tame κ) hr ord B t [] (by simp)
  obtain ⟨C', hC'⟩ := (H.tame (κ + 2 * r * ord.length) [] (by simp)).bound
  let V := (2 * K ^ 2) ^ ord.length
  have V0 : 0 ≤ V := by positivity
  let R : ℝ → (Fin n → Bool × Bool) → Ω → Waves := fun c B t => meters hr c (entries ord B (T t)) (S c κ) - value μ (entries ord B (T t)) • S c (κ + 2 * r * ord.length)
  let W : ℝ → Ω → Space := fun c t => ((size S c)⁻¹ : ℂ) • ∑ B, G t B • into (R c B t)
  let D : Ω → ℝ := fun t => ∑ B, ‖G t B‖ * (C B + V * |C'|)
  have Rb : ∀ᶠ c in atTop, ∀ B t, ‖into (R c B t)‖ ≤ (C B + V * |C'|) * size S c := by
    filter_upwards [eventually_all.mpr hC, hC', H.there] with c h1 h2 h3 B t
    rw [Real.norm_of_nonneg h3.le] at h1 h2
    rw [into.norm_map, add_mul, mul_assoc]
    refine (norm_sub_le _ _).trans (add_le_add (h1 B (T t)) ?_)
    rw [norm_smul]
    exact mul_le_mul (value_bounded bd ord B (T t)) (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h3.le)) (norm_nonneg _) V0
  have f := fades (ν := ν) (W := W) (D := D) (integrable_finset_sum _ fun B _ => (Gi B).norm.mul_const _) (fun c => ?_) ?_ ?_
  · -- the statement in terms of these vectors
    have Ri : ∀ᶠ c in atTop, ∀ B, Integrable (fun t => G t B • into (meters hr c (entries ord B (T t)) (S c κ))) ν := by
      filter_upwards [eventually_all.mpr hC] with c h1 B
      refine ((Gi B).norm.mul_const (C B * ‖size S c‖)).mono' ((Gi B).aestronglyMeasurable.smul ((entries_continuous hr ord B c _).comp_aestronglyMeasurable Tm)) (Eventually.of_forall fun t => ?_)
      rw [norm_smul, into.norm_map]
      exact mul_le_mul_of_nonneg_left (h1 B (T t)) (norm_nonneg _)
    have Vi : ∀ B, Integrable (fun t => G t B * value μ (entries ord B (T t))) ν := fun B => by
      refine ((Gi B).norm.mul_const V).mono' ((Gi B).aestronglyMeasurable.mul ((value_continuous cont ord B).comp_aestronglyMeasurable Tm)) (Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (value_bounded bd ord B (T t)) (norm_nonneg _)
    have o := (isLittleO_one_iff ℝ).mpr f
    refine IsLittleO.of_norm_left (((o.norm_norm).mul_isBigO (isBigO_refl (size S) atTop)).congr' ?_ (Eventually.of_forall fun c => by simp))
    filter_upwards [Ri, H.there] with c hc pos
    have s0 : (size S c : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have e1 : ∀ t, ∑ B, G t B • into (R c B t) = ∑ B, G t B • into (meters hr c (entries ord B (T t)) (S c κ)) - (∑ B, G t B * value μ (entries ord B (T t))) • into (S c (κ + 2 * r * ord.length)) := fun t => by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [R]
      rw [map_sub, map_smul, smul_sub, smul_smul]
    have e2 : ∫ t, W c t ∂ν = ((size S c)⁻¹ : ℂ) • ((∫ t, ∑ B, G t B • into (meters hr c (entries ord B (T t)) (S c κ)) ∂ν) - (∫ t, ∑ B, G t B * value μ (entries ord B (T t)) ∂ν) • into (S c (κ + 2 * r * ord.length))) := by
      simp only [W, e1]
      rw [integral_smul, integral_sub (integrable_finset_sum _ fun B _ => hc B) ((integrable_finset_sum _ fun B _ => Vi B).smul_const _), integral_smul_const]
    rw [e2, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg pos.le]
    field_simp
  · have m : AEStronglyMeasurable (fun t => ∑ B, G t B • into (R c B t)) ν := ?_
    · exact m.const_smul ((size S c)⁻¹ : ℂ)
    refine Finset.aestronglyMeasurable_fun_sum _ fun B _ => (Gi B).aestronglyMeasurable.smul ?_
    simp only [R, map_sub, map_smul]
    exact ((entries_continuous hr ord B c _).sub ((value_continuous cont ord B).smul continuous_const)).comp_aestronglyMeasurable Tm
  · filter_upwards [Rb, H.there] with c h1 pos t
    show ‖((size S c)⁻¹ : ℂ) • _‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg pos.le, inv_mul_le_iff₀ pos, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    rw [norm_smul]
    calc _ ≤ ‖G t B‖ * ((C B + V * |C'|) * size S c) := mul_le_mul_of_nonneg_left (h1 B t) (norm_nonneg _)
      _ = _ := by ring
  · obtain ⟨inj, ap⟩ := free
    filter_upwards [inj, ap] with t h1 h2
    filter_upwards [inj, h2] with t' h1' h2'
    have one : ∀ B B', Tendsto (fun c => ⟪R c B t, R c B' t'⟫_ℂ / ((size S c ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := fun B B' => by
      have a := apart H hr κ (entries ord B (T t)) (entries ord B' (T t')) (by
        have s : ∀ (B : Fin n → Bool × Bool) (t : Fin n → ℝ), (entries ord B t).map Prod.snd = ord.map t := fun B t => by simp [entries]
        rw [List.map_append, s, s, List.nodup_append]
        refine ⟨nd.map h1, nd.map h1', fun x hx y hy => ?_⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact h2' i j)
      simp only [len] at a
      have a' : (fun c => ⟪R c B t, R c B' t'⟫_ℂ) =o[atTop] fun c => ((size S c ^ 2 : ℝ) : ℂ) := by
        refine IsLittleO.of_norm_right (a.norm_right.congr_right fun c => ?_)
        rw [Complex.norm_real]
      exact a'.tendsto_div_nhds_zero
    have sum := tendsto_finset_sum (Finset.univ : Finset (Fin n → Bool × Bool)) fun B _ => tendsto_finset_sum (Finset.univ : Finset (Fin n → Bool × Bool)) fun B' _ => (one B B').const_mul (conj (G t B) * G t' B')
    simp only [mul_zero, Finset.sum_const_zero] at sum
    refine sum.congr fun c => ?_
    show _ = ⟪((size S c)⁻¹ : ℂ) • ∑ B, G t B • into (R c B t), ((size S c)⁻¹ : ℂ) • ∑ B, G t' B • into (R c B t')⟫_ℂ
    rw [inner_smul_left, inner_smul_right, sum_inner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [inner_smul_left, inner_smul_right, into.inner_map_map, map_inv₀, Complex.conj_ofReal]
    push_cast
    ring

#print axioms fades
#print axioms even
#print axioms smooth_shift
#print axioms Follows.const
#print axioms Follows.add
#print axioms Follows.create
#print axioms Follows.remove
#print axioms Follows.slide
#print axioms Follows.continuous
#print axioms post_continuous
#print axioms Follows.between
#print axioms meters_append
#print axioms meters_symm
#print axioms value_conj
#print axioms damp_over
#print axioms apart
#print axioms entries_tame
#print axioms entries_continuous
#print axioms value_continuous
#print axioms value_bounded
#print axioms weighed
end Weighed
