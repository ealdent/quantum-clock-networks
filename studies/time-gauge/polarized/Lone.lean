import Blur
import Watch

/- **One wave at any point.** The states with one quantum, as vectors that depend on a point of the half-plane. They depend smoothly on the point and are bounded away from the edge. What an instant sees of such a wave is written down. -/
namespace Lone
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- One quantum at the point `z`. -/
noncomputable def lone (a b : Bool) (z : ℂ) : Space := if h : 1 / 2 < z.re then into (create a b ⟨z, h⟩ empty) else 0

theorem lone_eq (a b : Bool) {z : ℂ} (h : 1 / 2 < z.re) : lone a b z = into (create a b ⟨z, h⟩ empty) := dif_pos h

/-- The point at the distance `k` from the edge. -/
noncomputable def place (k : ℂ) : Right := if h : 0 < k.re then ⟨k + 1 / 2, by rw [Complex.add_re]; norm_num; exact h⟩ else ⟨1, by norm_num⟩

theorem place_eq {k : ℂ} (h : 0 < k.re) : (place k).1 = k + 1 / 2 := by rw [place, dif_pos h]

theorem place_smooth : DifferentiableOn ℂ (fun k => (place k).1) right :=
  (differentiableOn_id.add_const (1 / 2 : ℂ)).congr fun _ hk => place_eq hk

theorem meet_smooth (a b : Bool) (s : Acts) : DifferentiableOn ℂ (fun k => meet s (put ((place k, a), b) bare)) right := by
  induction s using every with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact differentiableOn_const _
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact hx.add hy
  | mul k x hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact hx.const_mul k
  | one u => exact Fine.meet u (Fine.bare.put place_smooth a b)

/-- Overlaps with the states of finitely many letters are smooth. -/
theorem known_smooth (a b : Bool) (q : Waves) : DifferentiableOn ℂ (fun z => ⟪into q, lone a b z⟫_ℂ) far := by
  obtain ⟨s, hs⟩ := state_surjective (back q)
  have h := (meet_smooth a b s).comp (s := far) (f := fun z => z - 1 / 2) (differentiableOn_id.sub_const _) fun z hz => by
    show 0 < (z - 1 / 2).re
    have : 1 / 2 < z.re := hz
    rw [Complex.sub_re]
    norm_num
    exact this
  refine h.congr fun z hz => ?_
  have hz' : 1 / 2 < z.re := hz
  have p : 0 < (z - 1 / 2).re := by rw [Complex.sub_re]; norm_num; exact hz'
  have e : place (z - 1 / 2) = ⟨z, hz'⟩ := Subtype.ext (by rw [place_eq p]; ring)
  rw [lone_eq a b hz', into.inner_map_map, inner_eq, ← hs]
  show product (state s) (entry a b ⟨z, hz'⟩ vac) = meet s (put ((place (z - 1 / 2), a), b) bare)
  rw [e, vac, entry_state, product_state]

theorem double (z : ℂ) : conj z + z = ((2 * z.re : ℝ) : ℂ) := by rw [add_comm, Complex.add_conj]

/-- The overlap of two quanta of the same kind. -/
theorem lone_inner (a b : Bool) {y z : ℂ} (hy : 1 / 2 < y.re) (hz : 1 / 2 < z.re) : ⟪lone a b y, lone a b z⟫_ℂ = if a = b then (conj y + z) / (conj y + z - 1) else (conj y + z) / ((conj y + z) ^ 2 - 1) := by
  have r : 1 < (conj y + z).re := by rw [Complex.add_re, Complex.conj_re]; linarith
  rw [lone_eq _ _ hy, lone_eq _ _ hz, into.inner_map_map, singles]
  generalize conj y + z = s at r
  have n1 : s - 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  have n2 : s + 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  have n3 : s ^ 2 - 1 ≠ 0 := by rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]; exact mul_ne_zero n1 n2
  cases a <;> cases b <;> simp <;> field_simp <;> ring

/-- **The length of one quantum.** -/
theorem lone_length (a b : Bool) {z : ℂ} (h : 1 / 2 < z.re) : ‖lone a b z‖ ^ 2 = if a = b then 2 * z.re / (2 * z.re - 1) else 2 * z.re / ((2 * z.re) ^ 2 - 1) := by
  refine Complex.ofReal_injective ?_
  have e : ((‖lone a b z‖ ^ 2 : ℝ) : ℂ) = ⟪lone a b z, lone a b z⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [e, lone_inner a b h h, double]
  split_ifs <;> push_cast <;> rfl

/-- Quanta with the ends `a b` and `a a` are at right angles. -/
theorem lone_right (a : Bool) {y z : ℂ} (hy : 1 / 2 < y.re) (hz : 1 / 2 < z.re) : ⟪lone a (!a) y, lone a a z⟫_ℂ = 0 := by
  rw [lone_eq _ _ hy, lone_eq _ _ hz, into.inner_map_map, singles]
  cases a <;> simp

theorem lone_square_bounded (a b : Bool) {η : ℝ} (e0 : 0 < η) {z : ℂ} (hz : 1 / 2 + η ≤ z.re) : ‖lone a b z‖ ^ 2 ≤ 1 + 1 / (2 * η) := by
  have h : 1 / 2 < z.re := by linarith
  have k : 2 * z.re / (2 * z.re - 1) ≤ 1 + 1 / (2 * η) := by
    have : 2 * z.re / (2 * z.re - 1) = 1 + 1 / (2 * z.re - 1) := by
      have : 2 * z.re - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [this]
    have : 1 / (2 * z.re - 1) ≤ 1 / (2 * η) := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  rw [lone_length a b h]
  split_ifs
  · exact k
  · refine le_trans ?_ k
    refine div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)

theorem lone_bounded (a b : Bool) {η : ℝ} (e0 : 0 < η) {z : ℂ} (hz : 1 / 2 + η ≤ z.re) : ‖lone a b z‖ ≤ 1 + 1 / (2 * η) := by
  have sq := lone_square_bounded a b e0 hz
  have one : 1 ≤ 1 + 1 / (2 * η) := by
    have : 0 < 1 / (2 * η) := by positivity
    linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (sq.trans ?_)
  nlinarith

/-- **One quantum depends smoothly on its point.** -/
theorem lone_fair (a b : Bool) : Fair (lone a b) where
  smooth e z hz := by
    obtain ⟨r, r0, hr⟩ := far_ball hz
    have inside : ∀ w ∈ Metric.closedBall z (r / 2), 1 / 2 + r ≤ w.re := fun w hw => hr w (Metric.closedBall_subset_ball (by linarith) hw)
    refine (Ends.limit (R := r / 2) (by linarith) fun ε e0 => ?_).differentiableWithinAt
    have C0 : 0 < 1 + 1 / (2 * r) := by positivity
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp into_dense e (ε / (1 + 1 / (2 * r))) (by positivity)
    refine ⟨fun w => ⟪into q, lone a b w⟫_ℂ, (known_smooth a b q).mono fun w hw => show 1 / 2 < w.re by linarith [inside w hw], fun w hw => ?_⟩
    rw [← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [dist_eq_norm] at hq
    calc _ ≤ ε / (1 + 1 / (2 * r)) * (1 + 1 / (2 * r)) := mul_le_mul hq.le (lone_bounded a b r0 (inside w hw)) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  bounded η e0 := ⟨1 + 1 / (2 * η), by positivity, fun _ hz => lone_bounded a b e0 hz⟩

/-- **One quantum depends continuously on its point.** -/
theorem lone_continuous (a b : Bool) : ContinuousOn (lone a b) far := fun z hz => by
  have hz' : 1 / 2 < z.re := hz
  have o : ∀ᶠ w in 𝓝 z, 1 / 2 < w.re := far_open.mem_nhds hz
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨g, gc, i⟩ : ∃ g : ℂ → ℂ, ContinuousAt g (conj z + z) ∧ ∀ {y z : ℂ}, 1 / 2 < y.re → 1 / 2 < z.re → ⟪lone a b y, lone a b z⟫_ℂ = g (conj y + z) := by
    refine ⟨fun s => if a = b then s / (s - 1) else s / (s ^ 2 - 1), ?_, fun hy hz => lone_inner a b hy hz⟩
    have r : 1 < (conj z + z).re := by rw [Complex.add_re, Complex.conj_re]; linarith
    generalize conj z + z = s at r
    have n1 : s - 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
    have n2 : s + 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
    have n3 : s ^ 2 - 1 ≠ 0 := by rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]; exact mul_ne_zero n1 n2
    split_ifs
    · exact continuousAt_id.div (continuousAt_id.sub continuousAt_const) n1
    · exact continuousAt_id.div ((continuousAt_id.pow 2).sub continuousAt_const) n3
  have cc : Continuous fun w : ℂ => conj w := Complex.continuous_conj
  have t1 : Tendsto (fun w => g (conj w + w)) (𝓝 z) (𝓝 (g (conj z + z))) := gc.tendsto.comp ((cc.add continuous_id).tendsto z)
  have t2 : Tendsto (fun w => g (conj w + z)) (𝓝 z) (𝓝 (g (conj z + z))) := gc.tendsto.comp ((cc.add continuous_const).tendsto z)
  have t := (Complex.continuous_re.tendsto _).comp ((t1.sub (t2.const_mul 2)).add_const (g (conj z + z)))
  rw [show g (conj z + z) - 2 * g (conj z + z) + g (conj z + z) = 0 by ring, Complex.zero_re] at t
  have sq : Tendsto (fun w => ‖lone a b w - lone a b z‖ ^ 2) (𝓝 z) (𝓝 0) := by
    refine t.congr' (o.mono fun w hw => ?_)
    show (g (conj w + w) - 2 * g (conj w + z) + g (conj z + z)).re = ‖lone a b w - lone a b z‖ ^ 2
    rw [@norm_sub_sq ℂ, ← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ, i hw hw, i hw hz', i hz' hz']
    have two : ∀ v : ℂ, (2 * v).re = 2 * v.re := fun v => by simp
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, two]
  have := sq.sqrt
  simpa using this

/-- A quantum comes from a move. -/
theorem lone_moved (a b : Bool) (k : Ahead) (y z : Right) (h : y.1 + k.1 = z.1) : slide k (create a b y empty) = create a b z empty := by
  have : move k (entry a b y vac) = entry a b z vac := by
    rw [move_entry, move_vac, show shifted k y = z from Subtype.ext h]
  exact this

/-- The amount of the move. -/
noncomputable def amount (R : ℝ) (z : ℂ) (h : |R| + 1 / 2 < z.re) : Ahead := ⟨((|R| + (z.re - 1 / 2)) / 2 : ℝ), by rw [Complex.ofReal_re]; linarith [abs_nonneg R]⟩

theorem amount_far (R : ℝ) (z : ℂ) (h : |R| + 1 / 2 < z.re) : |R| < (amount R z h).1.re := by
  rw [amount, Complex.ofReal_re]
  linarith

/-- The point from which the quantum comes. -/
noncomputable def before (R : ℝ) (z : ℂ) (h : |R| + 1 / 2 < z.re) : Right := ⟨z - (amount R z h).1, by
  rw [Complex.sub_re, amount, Complex.ofReal_re]
  linarith⟩

theorem lone_deep (a b : Bool) (R : ℝ) (z : ℂ) (h : |R| + 1 / 2 < z.re) : create a b ⟨z, by linarith [abs_nonneg R]⟩ empty ∈ Deep R :=
  ⟨amount R z h, lt_of_le_of_lt (le_abs_self R) (amount_far R z h), _, lone_moved a b _ (before R z h) _ (sub_add_cancel _ _)⟩

theorem half : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)

/-- **What an instant sees of one quantum.** -/
theorem feel_lone (a b c d : Bool) (w : ℝ) {z : ℂ} (h1 : 1 / 2 < z.re) (h : 1 < z.re) (m : create c d ⟨z, h1⟩ empty ∈ Deep (1 / 2)) {s : ℂ} (hs : s = z + w * Complex.I) : feel a b w ⟨create c d ⟨z, h1⟩ empty, m⟩ =
    (s ^ 2 - 1)⁻¹ • ((s * (s - 1)) • (if a = b then create c d ⟨z, h1⟩ empty else 0) + s • (if c = b then create a d ⟨z, h1⟩ empty else 0)
    + if b = d then ∑ m, ((s - 1) • (if a = m then create c m ⟨z, h1⟩ empty else 0) + if c = m then create a m ⟨z, h1⟩ empty else 0) else 0) := by
  have h' : |(1 / 2 : ℝ)| + 1 / 2 < z.re := by rw [half]; linarith
  have f := amount_far (1 / 2) z h'
  rw [half] at f
  rw [feel_eq a b w ⟨create c d ⟨z, h1⟩ empty, m⟩ f (lone_moved c d _ (before (1 / 2) z h') ⟨z, h1⟩ (sub_add_cancel _ _))]
  refine one_letter _ a b c d _ _ ?_ (Subtype.ext ?_)
  · simp only [spot, before]
    rw [hs]
    ring
  · simp only [shifted, before]
    ring

theorem feel_same (a : Bool) (w : ℝ) {z : ℂ} (h1 : 1 / 2 < z.re) (h : 1 < z.re) (m : create a (!a) ⟨z, h1⟩ empty ∈ Deep (1 / 2)) {s : ℂ} (hs : s = z + w * Complex.I) :
    feel a a w ⟨create a (!a) ⟨z, h1⟩ empty, m⟩ = (s ^ 2 * (s ^ 2 - 1)⁻¹) • create a (!a) ⟨z, h1⟩ empty := by
  rw [feel_lone a a a (!a) w h1 h m hs, if_pos rfl, if_neg (by cases a <;> simp), add_zero, ← add_smul, smul_smul]
  congr 1
  ring

theorem feel_other (a : Bool) (w : ℝ) {z : ℂ} (h1 : 1 / 2 < z.re) (h : 1 < z.re) (m : create a (!a) ⟨z, h1⟩ empty ∈ Deep (1 / 2)) {s : ℂ} (hs : s = z + w * Complex.I) :
    feel a (!a) w ⟨create a (!a) ⟨z, h1⟩ empty, m⟩ = (s * (s ^ 2 - 1)⁻¹) • create a a ⟨z, h1⟩ empty := by
  rw [feel_lone a (!a) a (!a) w h1 h m hs]
  cases a
  · simp only [Bool.not_false, reduceCtorEq, if_false, smul_zero, if_true, Fintype.sum_bool, zero_add, add_zero]
    module
  · simp only [Bool.not_true, reduceCtorEq, if_false, smul_zero, if_true, Fintype.sum_bool, zero_add, add_zero]
    module

#print axioms lone_eq
#print axioms place_eq
#print axioms place_smooth
#print axioms meet_smooth
#print axioms known_smooth
#print axioms double
#print axioms lone_inner
#print axioms lone_length
#print axioms lone_right
#print axioms lone_square_bounded
#print axioms lone_bounded
#print axioms lone_fair
#print axioms lone_continuous
#print axioms lone_moved
#print axioms amount_far
#print axioms lone_deep
#print axioms half
#print axioms feel_lone
#print axioms feel_same
#print axioms feel_other
end Lone
