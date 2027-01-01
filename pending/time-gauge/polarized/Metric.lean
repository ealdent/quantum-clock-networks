import Faithful
import Symmetric

/- **The metric on the axis.** At every instant `w` the theory has a two by two matrix `M^{ab}(w)`. In the classical theory it holds the geometry on the axis: the length of a step along the axis and the twist. (These are the lengths and angles of the two directions of symmetry in the dual spacetime, which Korotkin and Samtleben use.) In every state of a dense set it has mean values, and these are always a real symmetric matrix that is positive definite: a geometry. -/
namespace Metric
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful
open scoped ComplexConjugate InnerProductSpace

/-- The point of the instant `w`, moved by `k`. -/
def spot (w : ℝ) (k : Ahead) (h : 1 / 2 < k.1.re) : Right := ⟨w * Complex.I + k.1, by simpa using h⟩

theorem lower_move (k : Ahead) (a b : Bool) (y : Right) (q : State) : lower a b y (move k q) = move k (lower a b (shifted k y) q) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (wipe_shift k a b y.1 s)

theorem back_lower (a b : Bool) (y : Right) (q : State) : back (lower a b y q) = lower a b y.bar (back q) := known fun p => by
  have h : ∀ p q : State, product (back p) (back q) = conj (product p q) := product_back
  have e : p = back (back p) := (back_back p).symm
  rw [e, h, product_lower, product_lower, ← back_entry, h]

/-- What an instant sees of a state does not depend on how the state is written. -/
theorem well (a b : Bool) (w : ℝ) {k m : Ahead} (hk : 1 / 2 < k.1.re) (hm : 1 / 2 < m.1.re) {q r : Waves} (h : slide k q = slide m r) : slide k (remove a b (spot w k hk) q) = slide m (remove a b (spot w m hm) r) := by
  have key : ∀ (k m : Ahead) (hk : 1 / 2 < k.1.re) (hm : 1 / 2 < m.1.re) (q r : Waves), k.1.re ≤ m.1.re → slide k q = slide m r → slide k (remove a b (spot w k hk) q) = slide m (remove a b (spot w m hm) r) := fun k m hk hm q r le h => by
    let d : Ahead := ⟨m.1 - k.1, by rw [Complex.sub_re]; linarith⟩
    have e : ∀ s : Waves, slide m s = slide k (slide d s) := fun s => by
      rw [slide_add]
      congr 2
      exact Subtype.ext (sub_add_cancel _ _).symm
    rw [e] at h
    rw [slide_injective k h, e]
    refine congrArg (slide k) ?_
    have c : shifted d (spot w k hk) = spot w m hm := Subtype.ext (by simp only [shifted, spot, d]; ring)
    rw [← c]
    exact lower_move d a b (spot w k hk) r
  rcases le_total k.1.re m.1.re with le | le
  · exact key k m hk hm q r le h
  · exact (key m k hm hk r q le h.symm).symm

theorem common {R : ℝ} (u v : Deep R) : ∃ k : Ahead, R < k.1.re ∧ ∃ q r, slide k q = u.1 ∧ slide k r = v.1 := by
  obtain ⟨u, k, hk, q, rfl⟩ := u
  obtain ⟨v, m, hm, r, rfl⟩ := v
  have go : ∀ (k m : Ahead) (r : Waves), k.1.re ≤ m.1.re → ∃ p, slide k p = slide m r := fun k m r le => ⟨slide ⟨m.1 - k.1, by rw [Complex.sub_re]; linarith⟩ r, by
    rw [slide_add]
    congr 2
    exact Subtype.ext (sub_add_cancel _ _)⟩
  rcases le_total k.1.re m.1.re with le | le
  · obtain ⟨p, hp⟩ := go k m r le
    exact ⟨k, hk, q, p, rfl, hp⟩
  · obtain ⟨p, hp⟩ := go m k q le
    exact ⟨m, hm, p, r, hp, rfl⟩

/-- **The operator `T₋^{ab}` at the instant `w`**, on the states that come from a move by more than half a Planck time. -/
noncomputable def feel (a b : Bool) (w : ℝ) (u : Deep (1 / 2)) : Waves := slide u.2.choose (remove a b (spot w u.2.choose u.2.choose_spec.1) u.2.choose_spec.2.choose)

theorem feel_eq (a b : Bool) (w : ℝ) (u : Deep (1 / 2)) {k : Ahead} (hk : 1 / 2 < k.1.re) {q : Waves} (h : slide k q = u.1) : feel a b w u = slide k (remove a b (spot w k hk) q) :=
  well a b w _ hk (u.2.choose_spec.2.choose_spec.trans h.symm)

theorem feel_add (a b : Bool) (w : ℝ) (u v : Deep (1 / 2)) : feel a b w (u + v) = feel a b w u + feel a b w v := by
  obtain ⟨k, hk, q, r, hq, hr⟩ := common u v
  rw [feel_eq a b w u hk hq, feel_eq a b w v hk hr, feel_eq a b w (u + v) hk (q := q + r) (by rw [map_add, hq, hr]; rfl), map_add, map_add]

theorem feel_smul (a b : Bool) (w : ℝ) (m : ℂ) (u : Deep (1 / 2)) : feel a b w (m • u) = m • feel a b w u := by
  obtain ⟨k, hk, q, _, hq, _⟩ := common u u
  rw [feel_eq a b w u hk hq, feel_eq a b w (m • u) hk (q := m • q) (by rw [map_smul, hq]; rfl), map_smul, map_smul]

/-- **The metric on the axis at the instant `w`**: `M^{ab} = Σ_c T₊^{ac} T₋^{bc}`, between two states. -/
noncomputable def metric (w : ℝ) (a b : Bool) (u v : Deep (1 / 2)) : ℂ := ∑ c, ⟪feel a c w u, feel b c w v⟫_ℂ

/-- **The metric is symmetric.** -/
theorem metric_symm (w : ℝ) (a b : Bool) (u v : Deep (1 / 2)) : metric w a b u v = metric w b a u v := by
  obtain ⟨k, hk, q, r, hq, hr⟩ := common u v
  have e : (spot w k hk).bar.1 + (spot w k hk).1 = k.1 + k.bar.1 := by
    show conj ((w : ℂ) * Complex.I + k.1) + (w * Complex.I + k.1) = k.1 + conj k.1
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have one : ∀ a b c : Bool, ⟪feel a c w u, feel b c w v⟫_ℂ = product (lower a c (spot w k hk).bar (back q)) (move ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩ (lower b c (spot w k hk) r)) := fun a b c => by
    rw [feel_eq a c w u hk hq, feel_eq b c w v hk hr]
    have h : ∀ q r : State, product (back (move k (lower a c (spot w k hk) q))) (move k (lower b c (spot w k hk) r)) = product (lower a c (spot w k hk).bar (back q)) (move ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩ (lower b c (spot w k hk) r)) := fun q r => by
      rw [back_move, back_lower, product_move, move_add]
    exact h q r
  have z := skew_zero (k := ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩) e (back q) r
  have off : metric w false true u v = metric w true false u v := by
    simp only [metric, one]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact z
  cases a <;> cases b
  · rfl
  · exact off
  · exact off.symm
  · rfl

theorem metric_conj (w : ℝ) (a b : Bool) (u v : Deep (1 / 2)) : conj (metric w a b u v) = metric w b a v u := by
  simp only [metric, map_sum, inner_conj_symm]

/-- The mean value of the metric in a state. -/
noncomputable def shape (w : ℝ) (u : Deep (1 / 2)) (a b : Bool) : ℝ := (metric w a b u u).re

/-- **The mean values of the metric are real.** -/
theorem shape_real (w : ℝ) (u : Deep (1 / 2)) (a b : Bool) : metric w a b u u = (shape w u a b : ℂ) :=
  (Complex.conj_eq_iff_re.mp ((metric_conj w a b u u).trans (metric_symm w b a u u))).symm

theorem shape_symm (w : ℝ) (u : Deep (1 / 2)) (a b : Bool) : shape w u a b = shape w u b a := congrArg Complex.re (metric_symm w a b u u)

/-- The length of a direction `x` is a sum of squares. -/
theorem squares (w : ℝ) (u : Deep (1 / 2)) (x : Bool → ℝ) : ∑ a, ∑ b, x a * shape w u a b * x b = ∑ c, ‖∑ a, (x a : ℂ) • feel a c w u‖ ^ 2 := by
  have h : ((∑ a, ∑ b, x a * shape w u a b * x b : ℝ) : ℂ) = ((∑ c, ‖∑ a, (x a : ℂ) • feel a c w u‖ ^ 2 : ℝ) : ℂ) := by
    have n : ∀ v : Waves, ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := fun v => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp only [Fintype.sum_bool, Complex.ofReal_add, n, Complex.ofReal_mul, ← shape_real, metric, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  exact Complex.ofReal_injective h

/-- **No direction has a negative length**, in any state and at any instant. -/
theorem shape_nonneg (w : ℝ) (u : Deep (1 / 2)) (x : Bool → ℝ) : 0 ≤ ∑ a, ∑ b, x a * shape w u a b * x b := by
  rw [squares]
  positivity

/-- All two by two minors of the matrix of operators. -/
theorem minors (z : Right) (a c : Bool) (q : State) : entry a false (up z) (entry c true z q) - entry a true (up z) (entry c false z q) = (if a = c then 0 else if a then -1 else 1 : ℂ) • q := by
  have p : ∀ a c, entry a false (up z) (entry c true z q) - entry a true (up z) (entry c false z q) + (entry c false (up z) (entry a true z q) - entry c true (up z) (entry a false z q)) = 0 := fun a c => by
    obtain ⟨s, rfl⟩ := state_surjective q
    have h := (state_eq (s := pairing z a c s) (t := 0)).mpr (by rw [sub_zero]; exact pairing_void z a c s)
    simp only [pairing, map_sub, map_add, map_zero] at h
    simp only [entry_state]
    rw [← h]
    abel
  have same : ∀ a, entry a false (up z) (entry a true z q) - entry a true (up z) (entry a false z q) = 0 := fun a => by
    have := p a a
    rw [← two_smul ℂ, smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have d := determinant z q
  cases a <;> cases c
  · simpa using same false
  · simpa using d
  · have := p true false
    rw [d] at this
    simpa using eq_neg_of_add_eq_zero_left this
  · simpa using same true

/-- The same for the operators that take away. -/
theorem lower_minors (z : Right) (a c : Bool) (q : State) : lower c true z (lower a false (up z) q) - lower c false z (lower a true (up z) q) = (if a = c then 0 else if a then -1 else 1 : ℂ) • q := known fun p => by
  rw [map_sub, product_lower, product_lower, product_lower, product_lower, ← LinearMap.sub_apply, ← map_sub, minors, map_smul, map_smul, LinearMap.smul_apply]

/-- **Every direction has a positive length**, in every state that comes from a move by more than three halves of a Planck time, at every instant. The geometry never degenerates. -/
theorem shape_pos (w : ℝ) (u : Deep (1 / 2)) (deep : u.1 ∈ Deep (3 / 2)) (u0 : u ≠ 0) {x : Bool → ℝ} (x0 : x ≠ 0) : 0 < ∑ a, ∑ b, x a * shape w u a b * x b := by
  refine lt_of_le_of_ne (shape_nonneg w u x) fun zero => ?_
  obtain ⟨k, hk, q, hq⟩ := deep
  have hk' : 1 / 2 < k.1.re := by linarith
  rw [squares] at zero
  have each : ∀ c, ∑ a, (x a : ℂ) • feel a c w u = 0 := fun c => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by positivity).mp zero.symm c (Finset.mem_univ c)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have row : ∀ c, ∑ a, (x a : ℂ) • remove a c (spot w k hk') q = 0 := fun c => by
    refine slide_injective k ?_
    rw [map_sum, map_zero, ← each c]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, feel_eq a c w u hk' hq]
  let z : Right := ⟨w * Complex.I + k.1 - 1, by
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.one_re]
    linarith⟩
  have e : up z = spot w k hk' := Subtype.ext (sub_add_cancel _ _)
  have q0 : q ≠ 0 := fun h => u0 (Subtype.ext (by rw [← hq, h, map_zero]; rfl))
  have key : ∀ (q : State), (∀ c, ∑ a, (x a : ℂ) • lower a c (spot w k hk') q = 0) → ∀ c, (∑ a, (x a : ℂ) * (if a = c then 0 else if a then -1 else 1 : ℂ)) • q = 0 := fun q row c => by
    have m := fun a => lower_minors z a c q
    rw [e] at m
    rw [Finset.sum_smul]
    simp only [mul_smul, ← m]
    have r0 := congrArg (lower c true z) (row false)
    have r1 := congrArg (lower c false z) (row true)
    simp only [Fintype.sum_bool, map_add, map_smul, map_zero] at r0 r1 ⊢
    rw [← sub_eq_zero.mpr (r0.trans r1.symm)]
    module
  have k0 := (smul_eq_zero.mp (key q row false)).resolve_right q0
  have k1 := (smul_eq_zero.mp (key q row true)).resolve_right q0
  refine x0 (funext fun a => ?_)
  cases a
  · simpa using k1
  · simpa using k0

/-- The vacuum belongs to all these states. -/
theorem empty_deep (R : ℝ) : empty ∈ Deep R := ⟨⟨(|R| + 1 : ℝ), by rw [Complex.ofReal_re]; positivity⟩, by rw [Complex.ofReal_re]; linarith [le_abs_self R], empty, move_vac _⟩

theorem feel_empty (a b : Bool) (w : ℝ) : feel a b w ⟨empty, empty_deep _⟩ = if a = b then empty else 0 := by
  rw [feel_eq a b w ⟨empty, empty_deep _⟩ (k := ⟨1, by simp⟩) (by norm_num) (q := empty) (move_vac _)]
  have h : lower a b (spot w ⟨1, by simp⟩ (by norm_num)) vac = if a = b then vac else 0 := lower_vac a b _
  refine (congrArg (move _) h).trans ?_
  split_ifs
  · exact move_vac _
  · exact map_zero _

/-- **In the vacuum space is flat.** -/
theorem flat (w : ℝ) (a b : Bool) : shape w ⟨empty, empty_deep _⟩ a b = if a = b then 1 else 0 := by
  have one : ⟪empty, empty⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, empty_length]; simp
  cases a <;> cases b <;> simp [shape, metric, feel_empty, one]

theorem pass_deep {R : ℝ} (t : ℝ) {u : Waves} (h : u ∈ Deep R) : pass t u ∈ Deep R := by
  obtain ⟨k, hk, q, rfl⟩ := h
  refine ⟨k, hk, pass t q, ?_⟩
  show slide k (slide (later t) q) = slide (later t) (slide k q)
  rw [slide_add, slide_add]
  congr 2
  exact Subtype.ext (add_comm _ _)

theorem feel_pass (a b : Bool) (w t : ℝ) (u : Deep (1 / 2)) : feel a b w ⟨pass t u.1, pass_deep t u.2⟩ = pass t (feel a b (w + t) u) := by
  obtain ⟨k, hk, q, _, hq, _⟩ := common u u
  have hk' : 1 / 2 < (k.1 + (later t).1).re := by rw [Complex.add_re]; linarith [(later t).2]
  let m : Ahead := ⟨k.1 + (later t).1, by linarith⟩
  have s : ∀ v : Waves, pass t (slide k v) = slide m v := fun v => slide_add (later t) k v
  rw [feel_eq a b (w + t) u hk hq, feel_eq a b w ⟨pass t u.1, pass_deep t u.2⟩ (k := m) hk' (q := q) (by rw [← s, hq]), s]
  congr 3
  refine Subtype.ext ?_
  simp only [spot, m, later]
  push_cast
  ring

/-- **Time carries the metric along**: to wait for the time `t` and look at the instant `w` is to look at the instant `w + t`. -/
theorem carried (w t : ℝ) (a b : Bool) (u v : Deep (1 / 2)) : metric w a b ⟨pass t u.1, pass_deep t u.2⟩ ⟨pass t v.1, pass_deep t v.2⟩ = metric (w + t) a b u v := by
  simp only [metric, feel_pass, LinearIsometry.inner_map_map]

#print axioms lower_move
#print axioms back_lower
#print axioms well
#print axioms common
#print axioms feel_eq
#print axioms feel_add
#print axioms feel_smul
#print axioms metric_symm
#print axioms metric_conj
#print axioms shape_real
#print axioms shape_symm
#print axioms squares
#print axioms shape_nonneg
#print axioms minors
#print axioms lower_minors
#print axioms shape_pos
#print axioms empty_deep
#print axioms feel_empty
#print axioms flat
#print axioms pass_deep
#print axioms feel_pass
#print axioms carried
end Metric
