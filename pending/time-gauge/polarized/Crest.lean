import Rungs
import Lone
import Reduced

/- **What the watch sees.** The states that are made by the entry `T^{11}` at several points. Letters of the first row, and letters `T^{22}`, are taken away from them by simple factors. So what a watch on the axis sees at several instants is a product, one factor for each instant and each wave. -/
namespace Crest
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur Lone Column Slit Rungs
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- The waves `T^{11}` at the points of a list. -/
noncomputable def crest : List Right → Waves
  | [] => empty
  | z :: r => create false false z (crest r)

/-- The factor of one point for one point. -/
theorem crest_lower (r : List Right) (y : Right) : lower false false y (crest r) = (r.map fun z => (y.1 + z.1) / (y.1 + z.1 - 1)).prod • (crest r : State)
    ∧ lower false true y (crest r) = 0 ∧ lower true true y (crest r) = (r.map fun z => (y.1 + z.1) / (y.1 + z.1 + 1)).prod • (crest r : State) := by
  induction r with
  | nil => exact ⟨by simpa [crest] using lower_vac false false y, by simpa [crest] using lower_vac false true y, by simpa [crest] using lower_vac true true y⟩
  | cons z r ih =>
    obtain ⟨a, b, c⟩ := ih
    have n1 := sum_ne' y z
    have n2 := dist_ne y z
    have e : (crest (z :: r) : State) = entry false false z (crest r) := rfl
    rw [e, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [exchange, square]
      simp only [Fintype.sum_bool, a, b, map_smul, map_zero, if_true]
      match_scalars
      field_simp
      ring
    · rw [exchange, b]
      simp
    · rw [exchange, b, c, square]
      simp only [map_smul, map_zero, reduceCtorEq, if_false]
      match_scalars
      field_simp

/-- What a wave of the first row sees of them. -/
theorem crest_first (b : Bool) (z : Right) (q : Waves) (r : List Right) : ⟪crest r, create false b z q⟫_ℂ = if b then 0 else (r.map fun w => (z.1 + conj w.1) / (z.1 + conj w.1 - 1)).prod * ⟪crest r, q⟫_ℂ := by
  rw [← inner_conj_symm, adjoint]
  cases b
  · have : remove false false z.bar (crest r) = _ := (crest_lower r z.bar).1
    rw [this, inner_smul_right, map_mul, inner_conj_symm, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_div₀, map_sub, map_add, map_one, Bool.false_eq_true, if_false]
    simp only [Right.bar, Complex.conj_conj]
  · have : remove false true z.bar (crest r) = 0 := (crest_lower r z.bar).2.1
    rw [this, inner_zero_right, map_zero, if_pos rfl]

/-- What a wave `T^{22}` sees of them. -/
theorem crest_last (z : Right) (q : Waves) (r : List Right) : ⟪crest r, create true true z q⟫_ℂ = (r.map fun w => (z.1 + conj w.1) / (z.1 + conj w.1 + 1)).prod * ⟪crest r, q⟫_ℂ := by
  rw [← inner_conj_symm, adjoint]
  have : remove true true z.bar (crest r) = _ := (crest_lower r z.bar).2.2
  rw [this, inner_smul_right, map_mul, inner_conj_symm, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_div₀, map_add, map_one]
  simp only [Right.bar, Complex.conj_conj]

theorem feel_deep (a b : Bool) (w : ℝ) (u : Deep (1 / 2)) : feel a b w u ∈ Deep (1 / 2) := ⟨_, u.2.choose_spec.1, _, rfl⟩

/-- What the watch leaves of a state at the instant `w`. -/
noncomputable def watch (w : ℝ) (u : Deep (1 / 2)) : Deep (1 / 2) := ⟨feel false false w u, feel_deep _ _ w u⟩

/-- **What the watch reads** in a state at the instants of a list, measured against empty space. -/
noncomputable def reads (ts : List ℝ) (u : Deep (1 / 2)) : ℂ := ⟪empty, (ts.foldl (fun u w => watch w u) u).1⟫_ℂ

/-- For one instant this is the entry `M^{11}` of the metric between empty space and the state. -/
theorem reads_one (w : ℝ) (u : Deep (1 / 2)) : reads [w] u = metric w false false ⟨empty, empty_deep _⟩ u := by
  simp [reads, watch, metric, feel_empty]

/-- The point of an instant. -/
noncomputable def mark (k : Ahead) (h : 1 / 2 < k.1.re) (w : ℝ) : Right := (spot w k h).bar

/-- **The readings are overlaps** with the waves `T^{11}` at the points of the instants. -/
theorem reads_slide (k : Ahead) (h : 1 / 2 < k.1.re) (ts : List ℝ) : ∀ (x : Waves) (u : Deep (1 / 2)), slide k x = u.1 → reads ts u = ⟪crest (ts.map (mark k h)), x⟫_ℂ := by
  have still : ∀ x : Waves, ⟪empty, slide k x⟫_ℂ = ⟪empty, x⟫_ℂ := fun x => by
    have e : slide k.bar empty = empty := move_vac _
    have b : k.bar.bar = k := Subtype.ext (Complex.conj_conj _)
    have := slide_inner k.bar empty x
    rw [e, b] at this
    exact this.symm
  induction ts with
  | nil => intro x u e; rw [reads, List.foldl_nil, ← e]; exact still x
  | cons t ts ih =>
    intro x u e
    have : slide k (remove false false (spot t k h) x) = (watch t u).1 := (feel_eq false false t u h e).symm
    rw [show reads (t :: ts) u = reads ts (watch t u) from rfl, ih _ _ this, List.map_cons, crest, adjoint, show (mark k h t).bar = spot t k h from Subtype.ext (Complex.conj_conj _)]

/-- To wait or to damp moves the points. -/
theorem crest_slide (k : Ahead) (r : List Right) : slide k (crest r) = crest (r.map (shifted k)) := by
  induction r with
  | nil => exact move_vac _
  | cons z r ih =>
    rw [List.map_cons, crest, crest, ← ih]
    exact move_entry k false false z (crest r)

theorem crest_deep (k : Ahead) (h : 1 / 2 < k.1.re) (r : List Right) : crest (r.map (shifted k)) ∈ Deep (1 / 2) := ⟨k, h, crest r, crest_slide k r⟩

/-- **The metric acts on these waves by a number and one more wave.** Between any state and waves `T^{11}` at the points of a list, the entry `M^{11}` at the instant `w` is a product of factors, one for each wave, times what the waves and the reading at `w` have in common. So products of `M^{11}` at several instants on empty space are waves `T^{11}` at these instants, with a number in front that depends on the differences of the instants only. -/
theorem metric_crest (k : Ahead) (h : 1 / 2 < k.1.re) (r : List Right) (w : ℝ) (u : Deep (1 / 2)) :
    metric w false false u ⟨crest (r.map (shifted k)), crest_deep k h r⟩ = ((r.map (shifted k)).map fun z => (z.1 + w * Complex.I) / (z.1 + w * Complex.I - 1)).prod * ⟪(watch w u).1, crest (r.map (shifted k))⟫_ℂ := by
  have a : feel false false w ⟨crest (r.map (shifted k)), crest_deep k h r⟩ = ((r.map (shifted k)).map fun z => (z.1 + w * Complex.I) / (z.1 + w * Complex.I - 1)).prod • crest (r.map (shifted k)) := by
    rw [feel_eq false false w _ h (crest_slide k r)]
    have : remove false false (spot w k h) (crest r) = _ := (crest_lower r (spot w k h)).1
    rw [this, map_smul, crest_slide, List.map_map]
    congr 3
    funext z
    simp only [spot, shifted, Function.comp_def]
    rw [show w * Complex.I + k.1 + z.1 = z.1 + k.1 + w * Complex.I by ring]
  have b : feel false true w ⟨crest (r.map (shifted k)), crest_deep k h r⟩ = 0 := by
    rw [feel_eq false true w _ h (crest_slide k r)]
    have : remove false true (spot w k h) (crest r) = 0 := (crest_lower r (spot w k h)).2.1
    rw [this, map_zero]
  rw [metric, Fintype.sum_bool, a, b, inner_zero_right, zero_add, inner_smul_right]
  rfl

/-- One factor for each instant. -/
theorem factors (k : Ahead) (h : 1 / 2 < k.1.re) (z : Right) (ts : List ℝ) : ((ts.map (mark k h)).map fun w => (z.1 + conj w.1) / (z.1 + conj w.1 - 1)).prod = (ts.map fun t => 1 + 1 * kern (z.1 + k.1) t).prod
    ∧ ((ts.map (mark k h)).map fun w => (z.1 + conj w.1) / (z.1 + conj w.1 + 1)).prod = (ts.map fun t => 1 + (-1) * kern (z.1 + k.1 + 2) t).prod := by
  have e : ∀ t : ℝ, conj (mark k h t).1 = t * Complex.I + k.1 := fun t => Complex.conj_conj _
  have r : ∀ t : ℝ, (z.1 + k.1 + t * Complex.I).re = z.1.re + k.1.re := fun t => by simp
  have z2 := z.2
  rw [List.map_map, List.map_map]
  refine ⟨congrArg List.prod (List.map_congr_left fun t _ => ?_), congrArg List.prod (List.map_congr_left fun t _ => ?_)⟩
  · have n : z.1 + k.1 - 1 + t * Complex.I ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this
      linarith
    show (z.1 + conj (mark k h t).1) / (z.1 + conj (mark k h t).1 - 1) = _
    rw [e, kern, show z.1 + (t * Complex.I + k.1) - 1 = z.1 + k.1 - 1 + t * Complex.I by ring]
    field_simp
    ring
  · have n : z.1 + k.1 + 2 - 1 + t * Complex.I ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this
      linarith
    show (z.1 + conj (mark k h t).1) / (z.1 + conj (mark k h t).1 + 1) = _
    rw [e, kern, show z.1 + (t * Complex.I + k.1) + 1 = z.1 + k.1 + 2 - 1 + t * Complex.I by ring]
    field_simp
    ring

/-- Empty space sees nothing of these waves. -/
theorem crest_empty (r : List Right) : ⟪crest r, empty⟫_ℂ = 1 := by
  induction r with
  | nil =>
    rw [crest, inner_self_eq_norm_sq_to_K, empty_length]
    simp
  | cons z r ih =>
    have : remove false false z.bar empty = empty := (lower_vac false false z.bar).trans (if_pos rfl)
    rw [crest, adjoint, this, ih]

/-- The length of a state with one more wave `T^{11}` is bounded away from the edge. -/
theorem crest_bounded (r : List Right) {η : ℝ} (e0 : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ z : Right, 1 / 2 + η ≤ z.1.re → ‖create false false z (crest r)‖ ≤ C := by
  have f : ∀ y w : Right, 1 / 2 + η ≤ y.1.re → ‖(y.1 + w.1) / (y.1 + w.1 - 1)‖ ≤ 1 + η⁻¹ := fun y w hy => by
    have w2 := w.2
    have re : η ≤ (y.1 + w.1 - 1).re := by
      rw [Complex.sub_re, Complex.add_re, Complex.one_re]
      linarith
    have n : y.1 + w.1 - 1 ≠ 0 := fun e => by rw [e, Complex.zero_re] at re; linarith
    have e : (y.1 + w.1) / (y.1 + w.1 - 1) = 1 + (y.1 + w.1 - 1)⁻¹ := by field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_inv]
    linarith [inv_anti₀ e0 (re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))]
  have all : ∀ (y : Right) (s : List Right), 1 / 2 + η ≤ y.1.re → ‖(s.map fun w => (y.1 + w.1) / (y.1 + w.1 - 1)).prod‖ ≤ (1 + η⁻¹) ^ s.length := fun y s hy => by
    induction s with
    | nil => simp
    | cons w s ih =>
      rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ, mul_comm]
      exact mul_le_mul ih (f y w hy) (norm_nonneg _) (by positivity)
  refine ⟨(1 + η⁻¹) ^ (r.length + 1) * ‖crest r‖, by positivity, fun z hz => ?_⟩
  have sq : ‖create false false z (crest r)‖ ^ 2 ≤ (1 + η⁻¹) ^ (r.length + 1) * ‖crest r‖ * ‖create false false z (crest r)‖ := by
    have low : remove false false z.bar (crest (z :: r)) = _ := (crest_lower (z :: r) z.bar).1
    have low' : remove false false z.bar (create false false z (crest r)) = ((z :: r).map fun w => (z.bar.1 + w.1) / (z.bar.1 + w.1 - 1)).prod • create false false z (crest r) := low
    have two : ‖create false false z (crest r)‖ ^ 2 = ‖⟪create false false z (crest r), create false false z (crest r)⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [two, adjoint, low', inner_smul_right, norm_mul, mul_assoc]
    refine mul_le_mul (all z.bar (z :: r) ?_) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    show 1 / 2 + η ≤ (conj z.1).re
    rwa [Complex.conj_re]
  by_cases h : ‖create false false z (crest r)‖ = 0
  · rw [h]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq_abs, abs_norm, pow_two] at sq; exact sq) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

/-- The same state as a vector that depends on the point of the added wave. -/
noncomputable def swelling (r : List Right) (z : ℂ) : Space := if h : 1 / 2 < z.re then into (create false false ⟨z, h⟩ (crest r)) else 0

theorem swelling_eq (r : List Right) {z : ℂ} (h : 1 / 2 < z.re) : swelling r z = into (create false false ⟨z, h⟩ (crest r)) := dif_pos h

/-- The letters behind these waves. -/
noncomputable def letters (r : List Right) : Acts := r.foldr (fun z s => put ((z, false), false) s) bare

theorem letters_state (r : List Right) : state (letters r) = crest r := by
  induction r with
  | nil => rfl
  | cons z r ih => rw [letters, List.foldr_cons, ← entry_state]; exact congrArg (entry false false z) ih

theorem letters_fine (r : List Right) : Fine fun _ => letters r := by
  induction r with
  | nil => exact Fine.bare
  | cons z r ih => exact ih.put (differentiableOn_const _) false false

theorem letters_smooth (r : List Right) (s : Acts) : DifferentiableOn ℂ (fun k => meet s (put ((place k, false), false) (letters r))) right := by
  induction s using every with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact differentiableOn_const _
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact hx.add hy
  | mul k x hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact hx.const_mul k
  | one u => exact Fine.meet u ((letters_fine r).put place_smooth false false)

theorem swelling_known (r : List Right) (q : Waves) : DifferentiableOn ℂ (fun z => ⟪into q, swelling r z⟫_ℂ) far := by
  obtain ⟨s, hs⟩ := state_surjective (back q)
  have h := (letters_smooth r s).comp (s := far) (f := fun z => z - 1 / 2) (differentiableOn_id.sub_const _) fun z hz => by
    show 0 < (z - 1 / 2).re
    have : 1 / 2 < z.re := hz
    rw [Complex.sub_re]
    norm_num
    exact this
  refine h.congr fun z hz => ?_
  have hz' : 1 / 2 < z.re := hz
  have p : 0 < (z - 1 / 2).re := by rw [Complex.sub_re]; norm_num; exact hz'
  have e : place (z - 1 / 2) = ⟨z, hz'⟩ := Subtype.ext (by rw [place_eq p]; ring)
  rw [swelling_eq r hz', into.inner_map_map, inner_eq, ← hs]
  show product (state s) (entry false false ⟨z, hz'⟩ (crest r)) = meet s (put ((place (z - 1 / 2), false), false) (letters r))
  rw [e, ← letters_state, entry_state, product_state]

/-- **The state depends smoothly on the added point**, and it is bounded away from the edge. -/
theorem swelling_fair (r : List Right) : Fair (swelling r) := by
  have bounded : ∀ η > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 / 2 + η ≤ z.re → ‖swelling r z‖ ≤ C := fun η e0 => by
    obtain ⟨C, C0, hC⟩ := crest_bounded r e0
    refine ⟨C, C0, fun z hz => ?_⟩
    rw [swelling_eq r (by linarith : 1 / 2 < z.re), into.norm_map]
    exact hC _ hz
  refine ⟨fun e z hz => ?_, bounded⟩
  obtain ⟨ρ, r0, hr⟩ := far_ball hz
  obtain ⟨C, C0, hC⟩ := bounded ρ r0
  have inside : ∀ w ∈ Metric.closedBall z (ρ / 2), 1 / 2 + ρ ≤ w.re := fun w hw => hr w (Metric.closedBall_subset_ball (by linarith) hw)
  refine (Ends.limit (R := ρ / 2) (by linarith) fun ε e0 => ?_).differentiableWithinAt
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp into_dense e (ε / (C + 1)) (by positivity)
  refine ⟨fun w => ⟪into q, swelling r w⟫_ℂ, (swelling_known r q).mono fun w hw => show 1 / 2 < w.re by linarith [inside w hw], fun w hw => ?_⟩
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [dist_eq_norm] at hq
  calc _ ≤ ε / (C + 1) * (C + 1) := mul_le_mul hq.le ((hC w (inside w hw)).trans (by linarith)) (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

#print axioms crest_lower
#print axioms crest_first
#print axioms crest_last
#print axioms feel_deep
#print axioms reads_one
#print axioms reads_slide
#print axioms crest_slide
#print axioms crest_deep
#print axioms metric_crest
#print axioms factors
#print axioms crest_empty
#print axioms crest_bounded
#print axioms swelling_eq
#print axioms letters_state
#print axioms letters_fine
#print axioms letters_smooth
#print axioms swelling_known
#print axioms swelling_fair
end Crest
