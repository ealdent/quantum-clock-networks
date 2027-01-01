import Crest

/- **Nothing that the watch shows during a stretch of time is a state.** Take any recipe that uses the entry `M^{11}` of the metric at up to `N` instants, and averages over the instants with any weights. The only condition is that no instant lies in some stretch of time, however short. Apply it to empty space. If the result is a state, then it is a multiple of empty space. -/
namespace Nothing
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur Lone Column Reduced Nearby Slit Rungs Crest
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

variable {p q : ℝ} (A : Recipe p q) (k : Ahead) (hk : 1 / 2 < k.1.re)

/-- What the instants `t` leave of a state. -/
noncomputable def marks {n : ℕ} (t : Fin n → ℝ) : List Right := (List.ofFn t).map (mark k hk)

/-- The pairs that belong to waves `T^{11}`. -/
noncomputable def pairs (zs : List Right) : List (ℂ × ℂ) := zs.map fun z => (1, z.1 + k.1)

theorem first_factor (z : Right) {n : ℕ} (t : Fin n → ℝ) : ((marks k hk t).map fun w => (z.1 + conj w.1) / (z.1 + conj w.1 - 1)).prod = ∏ j, (1 + 1 * kern (z.1 + k.1) (t j)) := by
  rw [marks, (factors k hk z _).1, List.map_ofFn, List.prod_ofFn]
  rfl

theorem last_factor (z : Right) {n : ℕ} (t : Fin n → ℝ) : ((marks k hk t).map fun w => (z.1 + conj w.1) / (z.1 + conj w.1 + 1)).prod = ∏ j, (1 + (-1) * kern (z.1 + k.1 + 2) (t j)) := by
  rw [marks, (factors k hk z _).2, List.map_ofFn, List.prod_ofFn]
  rfl

theorem crest_crest (zs : List Right) {n : ℕ} (t : Fin n → ℝ) : ⟪crest (marks k hk t), crest zs⟫_ℂ = ∏ j, factor (pairs k zs) (t j) := by
  induction zs with
  | nil => rw [crest, crest_empty]; simp [pairs, Rungs.factor]
  | cons z zs ih =>
    rw [crest, crest_first, if_neg Bool.false_ne_true, first_factor, ih, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (factor_cons _ _ _ _).symm

/-- The recipe with factors in front, applied to empty space and measured against a state. -/
def Good (L : ℝ) (c : ℂ) (x : Waves) : Prop := ∀ l : List (ℂ × ℂ), (∀ p ∈ l, L < p.2.re) → (∀ n, Integrable (fun t => A.G n t * ((∏ j, factor l (t j)) * ⟪crest (marks k hk t), x⟫_ℂ)) (A.μ n)) ∧
  ∑ n ∈ Finset.range A.size, ∫ t, A.G n t * ((∏ j, factor l (t j)) * ⟪crest (marks k hk t), x⟫_ℂ) ∂A.μ n = c * ⟪empty, x⟫_ℂ

variable {A k hk} {L : ℝ} {c : ℂ}

theorem good_zero : Good A k hk L c 0 := fun l _ => by simp

theorem good_add {x y : Waves} (hx : Good A k hk L c x) (hy : Good A k hk L c y) : Good A k hk L c (x + y) := fun l hl => by
  obtain ⟨i, e⟩ := hx l hl
  obtain ⟨i', e'⟩ := hy l hl
  simp only [inner_add_right, mul_add]
  refine ⟨fun n => (i n).add (i' n), ?_⟩
  rw [← e, ← e', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => integral_add (i n) (i' n)

theorem good_smul (m : ℂ) {x : Waves} (hx : Good A k hk L c x) : Good A k hk L c (m • x) := fun l hl => by
  obtain ⟨i, e⟩ := hx l hl
  have r : ∀ n (t : Fin n → ℝ), A.G n t * ((∏ j, factor l (t j)) * ⟪crest (marks k hk t), m • x⟫_ℂ) = m * (A.G n t * ((∏ j, factor l (t j)) * ⟪crest (marks k hk t), x⟫_ℂ)) := fun n t => by
    rw [inner_smul_right]
    ring
  simp only [r]
  refine ⟨fun n => (i n).const_mul m, ?_⟩
  simp only [integral_const_mul]
  rw [← Finset.mul_sum, e, inner_smul_right]
  ring

/-- A state whose factor can be put in front. -/
theorem good_front {x y : Waves} {m w : ℂ} (hw : L < w.re) (f : ∀ n (t : Fin n → ℝ), ⟪crest (marks k hk t), y⟫_ℂ = (∏ j, (1 + m * kern w (t j))) * ⟪crest (marks k hk t), x⟫_ℂ) (s : ⟪empty, y⟫_ℂ = ⟪empty, x⟫_ℂ)
    (hx : Good A k hk L c x) : Good A k hk L c y := fun l hl => by
  have := hx ((m, w) :: l) fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hw) (hl p)
  have r : ∀ n (t : Fin n → ℝ), (∏ j, factor ((m, w) :: l) (t j)) * ⟪crest (marks k hk t), x⟫_ℂ = (∏ j, factor l (t j)) * ⟪crest (marks k hk t), y⟫_ℂ := fun n t => by
    simp only [factor_cons, Finset.prod_mul_distrib, f]
    ring
  simpa only [r, s] using this

theorem good_first (b : Bool) (z : Right) (hz : L < z.1.re + k.1.re) {x : Waves} (hx : Good A k hk L c x) : Good A k hk L c (create false b z x) := by
  have s := crest_first b z x []
  cases b
  · refine good_front (m := 1) (w := z.1 + k.1) (by rwa [Complex.add_re]) (fun n t => ?_) (by simpa [crest] using s) hx
    rw [crest_first, if_neg Bool.false_ne_true, first_factor]
  · intro l _
    have s' : ⟪empty, create false true z x⟫_ℂ = 0 := by simpa [crest] using s
    simp only [crest_first, if_true, mul_zero, s']
    simp

theorem good_last (z : Right) (hz : L < z.1.re + k.1.re) {x : Waves} (hx : Good A k hk L c x) : Good A k hk L c (create true true z x) := by
  have s := crest_last z x []
  refine good_front (m := -1) (w := z.1 + k.1 + 2) ?_ (fun n t => ?_) (by simpa [crest] using s) hx
  · rw [Complex.add_re, Complex.add_re, Complex.re_ofNat]
    linarith
  · rw [crest_last, last_factor]

theorem good_empty (L1 : 1 ≤ L) (h : ∀ l : List (ℂ × ℂ), (∀ p ∈ l, L < p.2.re) → value A (factor l) = c) : Good A k hk L c empty := fun l hl => by
  simp only [crest_empty, mul_one]
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨K, hK⟩ := factor_small l fun p hp => by linarith [hl p hp]
    exact term_integrable A n (product_measurable (factor_measurable l)) fun t => product_small t fun j => hK _
  · rw [inner_self_eq_norm_sq_to_K, empty_length]
    simpa using h l hl

open Classical in
theorem good_built (L1 : 1 ≤ L) (hL : L ≤ 1 / 2 + k.1.re) (h : ∀ l : List (ℂ × ℂ), (∀ p ∈ l, L < p.2.re) → value A (factor l) = c) {H : Finset Right} {x : State} (hx : Built H x) : Good A k hk L c x := by
  have r : ∀ z : Right, L < z.1.re + k.1.re := fun z => by linarith [z.2]
  induction hx with
  | column B =>
    induction B using Finset.induction_on with
    | empty => rw [column_empty]; exact good_empty L1 h
    | insert z B hz ih => rw [column_insert hz]; exact good_last z (r z) ih
  | raise b _ _ ih => exact good_first b _ (r _) ih
  | zero => exact good_zero
  | add _ _ h h' => exact good_add h h'
  | smul m _ h => exact good_smul m h

/-- The amount of the move that is used. -/
noncomputable def far (R : ℝ) : Ahead := ahead (|R| + 1) (by positivity)

theorem far_re (R : ℝ) : (far R).1.re = |R| + 1 := Complex.ofReal_re _

theorem far_half (R : ℝ) : 1 / 2 < (far R).1.re := by rw [far_re]; linarith [abs_nonneg R]

theorem word_still (w : Word Place) : Smooth fun _ : ℝ => word w := by
  induction w with
  | nil => exact Smooth.bare
  | cons l r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := l
    simp only [← put_word]
    exact ih.put continuous_const a b

/-- Words with points at different heights come near to every word. -/
theorem word_near (w : Word Place) : Tendsto (fun t : ℝ => into (state (word (nudge t w)) : Waves)) (𝓝[>] 0) (𝓝 (into (state (word w) : Waves))) := by
  let a : ℝ → Acts := fun t => word (nudge t w) + (-1 : ℂ) • word w
  have sm : Smooth a := (nudge_smooth w).add (Smooth.smul continuous_const (word_still w))
  have c : Continuous fun t => (meet (bar facing (a t)) (a t)).re := Complex.continuous_re.comp (sm.bar.meet sm)
  have a0 : a 0 = 0 := by simp only [a, nudge_zero]; module
  have l : Tendsto (fun t => (meet (bar facing (a t)) (a t)).re) (𝓝[>] 0) (𝓝 0) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [a0] using this
  have e : ∀ t, (meet (bar facing (a t)) (a t)).re = ‖into (state (word (nudge t w)) : Waves) - into (state (word w) : Waves)‖ ^ 2 := fun t => by
    have s : (state (a t) : Waves) = (state (word (nudge t w)) : Waves) - (state (word w) : Waves) := by
      have : state (a t) = state (word (nudge t w)) + (-1 : ℂ) • state (word w) := by rw [map_add, map_smul]
      refine this.trans ?_
      rw [neg_one_smul, ← sub_eq_add_neg]
    rw [← map_sub, into.norm_map, ← s, @norm_sq_eq_re_inner ℂ]
    rfl
  simp only [e] at l
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using l.sqrt

/-- **No state but empty space.** Take any recipe that averages products of the entry `M^{11}` over instants outside of a stretch of time. Suppose its result on empty space is a state `Ψ`. It is enough to know this for its overlaps with states whose high energies are damped as much as one likes. Then `Ψ` is empty space times a number, and the number is the sum of the weights. -/
theorem nothing (pq : p < q) (A : Recipe p q) (R : ℝ) (Ψ : Space)
    (h : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪Ψ, into u.1⟫_ℂ = ∑ n ∈ Finset.range A.size, ∫ t, A.G n t * reads (List.ofFn t) u ∂A.μ n) :
    Ψ = conj (∑ n ∈ Finset.range A.size, ∫ t, A.G n t ∂A.μ n) • into empty := by
  classical
  let k := far R
  have kr : k.1.re = |R| + 1 := far_re R
  have hk : 1 / 2 < k.1.re := far_half R
  have R0 := abs_nonneg R
  set c := ∑ n ∈ Finset.range A.size, ∫ t, A.G n t ∂A.μ n with hc
  let L := 1 / 2 + k.1.re
  have L1 : 1 ≤ L := by simp only [L]; linarith
  -- the overlaps with moved states
  have seen : ∀ x : Waves, ⟪Ψ, into (slide k x)⟫_ℂ = ∑ n ∈ Finset.range A.size, ∫ t, A.G n t * ⟪crest (marks k hk t), x⟫_ℂ ∂A.μ n := fun x => by
    have m : slide k x ∈ Deep (1 / 2) := ⟨k, hk, x, rfl⟩
    refine (h ⟨slide k x, m⟩ ⟨k, by rw [kr]; linarith [le_abs_self R], x, rfl⟩).trans (Finset.sum_congr rfl fun n _ => integral_congr_ae (Eventually.of_forall fun t => ?_))
    exact congrArg (A.G n t * ·) (reads_slide k hk (List.ofFn t) x ⟨slide k x, m⟩ rfl)
  have waves : ∀ zs : List Right, ⟪Ψ, into (slide k (crest zs))⟫_ℂ = value A (Rungs.factor (pairs k zs)) := fun zs => by
    rw [seen]
    simp only [crest_crest]
    rfl
  have points : ∀ y : ℂ, L < y.re → ∃ z : Right, z.1 + k.1 = y := fun y hy => ⟨⟨y - k.1, by rw [Complex.sub_re]; simp only [L] at hy; linarith⟩, sub_add_cancel _ _⟩
  have pairs_far : ∀ zs : List Right, ∀ p ∈ pairs k zs, 1 < p.2.re := fun zs p hp => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
    show 1 < (z.1 + k.1).re
    rw [Complex.add_re]
    linarith [z.2]
  -- one more point adds nothing
  have same : ∀ zs : List Right, value A (Rungs.factor (pairs k zs)) = c := fun zs => by
    induction zs with
    | nil => simp [pairs, Rungs.factor, value, hc]
    | cons z zs ih =>
      obtain ⟨K, hK⟩ := factor_small (pairs k zs) (pairs_far zs)
      obtain ⟨C, _, hC⟩ := (swelling_fair (zs.map (shifted k))).bounded (1 / 4) (by norm_num)
      have step := value_same A pq (factor_measurable (pairs k zs)) hK (F := fun y => ⟪Ψ, swelling (zs.map (shifted k)) y⟫_ℂ) (C := ‖Ψ‖ * C) (L := L) ((swelling_fair _).smooth Ψ)
        (fun y hy => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC y (by linarith)) (norm_nonneg _))) (fun y hy => ?_) (y := z.1 + k.1) (by rw [Complex.add_re]; simp only [L]; linarith [z.2])
      · rw [← ih, ← step]
        congr 1
        funext t
        rw [show pairs k (z :: zs) = (1, z.1 + k.1) :: pairs k zs from rfl, factor_cons, one_mul]
      · obtain ⟨x, rfl⟩ := points y hy
        have r : 1 / 2 < (x.1 + k.1).re := by rw [Complex.add_re]; linarith [x.2]
        have e : into (create false false ⟨x.1 + k.1, r⟩ (crest (zs.map (shifted k)))) = into (slide k (crest (x :: zs))) := by
          rw [crest_slide]
          rfl
        show ⟪Ψ, swelling (zs.map (shifted k)) (x.1 + k.1)⟫_ℂ = _
        rw [swelling_eq _ r, e, waves]
        congr 1
        funext t
        rw [show pairs k (x :: zs) = (1, x.1 + k.1) :: pairs k zs from rfl, factor_cons, one_mul]
  have all : ∀ l : List (ℂ × ℂ), (∀ p ∈ l, L < p.2.re) → value A (Rungs.factor l) = c := fun l hl => by
    refine all_numbers A L1 (fun ys hys => ?_) l hl
    obtain ⟨zs, rfl⟩ : ∃ zs : List Right, ys = zs.map fun z => z.1 + k.1 := by
      clear hl
      induction ys with
      | nil => exact ⟨[], rfl⟩
      | cons y ys ih =>
        obtain ⟨zs, hz⟩ := ih fun y hy => hys y (List.mem_cons_of_mem _ hy)
        obtain ⟨z, e⟩ := points y (hys y List.mem_cons_self)
        exact ⟨z :: zs, by rw [List.map_cons, e, hz]⟩
    rw [List.map_map]
    exact same zs
  -- states with points at different heights
  have built : ∀ {H : Finset Right} {x : State}, Built H x → ⟪Ψ, into (slide k (x : Waves))⟫_ℂ = c * ⟪empty, (x : Waves)⟫_ℂ := fun hx => by
    have := (good_built (A := A) (k := k) (hk := hk) L1 le_rfl all hx [] (by simp)).2
    rw [seen, ← this]
    simp [Rungs.factor]
  have words : ∀ w : Word Place, ⟪Ψ, into (slide k (state (word w) : Waves))⟫_ℂ = c * ⟪empty, (state (word w) : Waves)⟫_ℂ := fun w => by
    have pos : 0 ≤ |R| + 1 := by positivity
    have m : ∀ x : Waves, into (slide k x) = damp (|R| + 1) pos (into x) := fun x => (damp_into _ _ x).symm
    simp only [m, ← into.inner_map_map empty]
    have t1 : Tendsto (fun t : ℝ => ⟪Ψ, damp (|R| + 1) pos (into (state (word (nudge t w))))⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪Ψ, damp (|R| + 1) pos (into (state (word w)))⟫_ℂ) :=
      ((continuous_const.inner (damp (|R| + 1) pos).continuous).tendsto _).comp (word_near w)
    have t2 : Tendsto (fun t : ℝ => c * ⟪into empty, into (state (word (nudge t w)))⟫_ℂ) (𝓝[>] 0) (𝓝 (c * ⟪into empty, into (state (word w))⟫_ℂ)) :=
      ((continuous_const.mul (continuous_const.inner continuous_id)).tendsto _).comp (word_near w)
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [soon_level w] with t ht
    show ⟪Ψ, damp (|R| + 1) pos (into (state (word (nudge t w))))⟫_ℂ = _
    rw [← m, built (word_built _ ht).1, into.inner_map_map]
  have every' : ∀ x : Waves, ⟪Ψ, into (slide k x)⟫_ℂ = c * ⟪empty, x⟫_ℂ := fun x => by
    obtain ⟨s, rfl⟩ := state_surjective x
    induction s using every with
    | zero => simp
    | add x y hx hy =>
      have e : ∀ x y : Waves, ⟪Ψ, into (slide k (x + y))⟫_ℂ = ⟪Ψ, into (slide k x)⟫_ℂ + ⟪Ψ, into (slide k y)⟫_ℂ := fun x y => by rw [map_add, map_add, inner_add_right]
      rw [map_add]
      refine (e _ _).trans ?_
      rw [hx, hy, ← mul_add]
      exact congrArg _ (inner_add_right _ _ _).symm
    | mul a x hx =>
      have e : ∀ x : Waves, ⟪Ψ, into (slide k (a • x))⟫_ℂ = a * ⟪Ψ, into (slide k x)⟫_ℂ := fun x => by rw [map_smul, map_smul, inner_smul_right]
      rw [map_smul]
      refine (e _).trans ?_
      rw [hx]
      refine Eq.trans ?_ (congrArg _ (inner_smul_right _ _ _).symm)
      ring
    | one w => exact words w
  -- the state itself
  have pos : 0 ≤ |R| + 1 := by positivity
  have zero : Ψ - conj c • into empty = 0 := by
    refine damp_injective pos ?_
    have o : ∀ x : Waves, ⟪damp (|R| + 1) pos (Ψ - conj c • into empty), into x⟫_ℂ = 0 := fun x => by
      have st : ⟪into empty, into (slide k x)⟫_ℂ = ⟪empty, x⟫_ℂ := by
        have b : k.bar = k := ahead_bar _
        have e : slide k empty = empty := move_vac _
        have := slide_inner k empty x
        rw [b, e] at this
        rw [into.inner_map_map, this]
      rw [damp_inner, damp_into, inner_sub_left, inner_smul_left, Complex.conj_conj]
      show ⟪Ψ, into (slide k x)⟫_ℂ - c * ⟪into empty, into (slide k x)⟫_ℂ = 0
      rw [every', st, sub_self]
    have f : (fun v => ⟪damp (|R| + 1) pos (Ψ - conj c • into empty), v⟫_ℂ) = fun _ => 0 := into_dense.equalizer (by fun_prop) (by fun_prop) (funext o)
    exact inner_self_eq_zero.mp (congrFun f _)
  exact sub_eq_zero.mp zero

#print axioms first_factor
#print axioms last_factor
#print axioms crest_crest
#print axioms good_zero
#print axioms good_add
#print axioms good_smul
#print axioms good_front
#print axioms good_first
#print axioms good_last
#print axioms good_empty
#print axioms good_built
#print axioms far_re
#print axioms far_half
#print axioms word_still
#print axioms word_near
#print axioms nothing
end Nothing
