import Metric
import Emergent

/- **A gravitational wave passes the axis.** The state is flat space plus one quantum of the second polarization. The mean value of the metric then has an off-diagonal part. It rises, is largest at the instant zero and fades again. In every state the metric is the flat one long before and long after. -/
namespace Pulse
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Emergent
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- Combinations with coefficients that converge. -/
inductive Nears {α : Type*} (l : Filter α) : (α → Acts) → Acts → Prop
  | same (s : Acts) : Nears l (fun _ => s) s
  | add {f g : α → Acts} {s t : Acts} : Nears l f s → Nears l g t → Nears l (fun i => f i + g i) (s + t)
  | smul {f : α → Acts} {s : Acts} {m : α → ℂ} {c : ℂ} (hm : Tendsto m l (𝓝 c)) : Nears l f s → Nears l (fun i => m i • f i) (c • s)

theorem Nears.map {α : Type*} {l : Filter α} {f : α → Acts} {s : Acts} (h : Nears l f s) (F : Acts →ₗ[ℂ] Waves) : Tendsto (fun i => F (f i)) l (𝓝 (F s)) := by
  induction h with
  | same s => exact tendsto_const_nhds
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul hm _ hf => simp only [map_smul]; exact hm.smul hf

theorem Nears.put {α : Type*} {l : Filter α} {f : α → Acts} {s : Acts} (h : Nears l f s) (p : Place × Bool) : Nears l (fun i => Swaps.put p (f i)) (Swaps.put p s) := by
  induction h with
  | same s => exact Nears.same _
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul hm _ hf => simp only [map_smul]; exact hf.smul hm

/-- **Far away in time an operator that takes away does nothing**, except to compare its two directions. -/
theorem wipe_far {α : Type*} {l : Filter α} {y : α → ℂ} (hy : Tendsto (fun i => ‖y i‖) l atTop) (s : Acts) (a b : Bool) : Nears l (fun i => wipe a b (y i) s) (if a = b then s else 0) := by
  induction s using every generalizing a b with
  | zero => simpa using Nears.same (l := l) (0 : Acts)
  | add x x' hx hx' =>
    have := (hx a b).add (hx' a b)
    simp only [map_add]
    split_ifs at this ⊢
    · exact this
    · simpa using this
  | mul k x hx =>
    have := (hx a b).smul (tendsto_const_nhds (x := k))
    simp only [map_smul]
    split_ifs at this ⊢
    · exact this
    · simpa using this
  | one w =>
    induction w generalizing a b with
    | nil =>
      have : ∀ i, wipe a b (y i) (word []) = if a = b then bare else 0 := fun i => wipe_bare a b (y i)
      simp only [this]
      exact Nears.same _
    | cons p r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := p
      have big : Tendsto (fun i => ‖y i + z.1‖) l atTop := by
        refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (-‖z.1‖) hy)
        have := norm_sub_norm_le (y i) (-z.1)
        rw [norm_neg, sub_neg_eq_add] at this
        linarith
      have inv : Tendsto (fun i => (y i + z.1)⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using big.inv_tendsto_atTop)
      have ne : ∀ᶠ i in l, y i + z.1 ≠ 0 ∧ (y i + z.1) ^ 2 - 1 ≠ 0 := by
        filter_upwards [big.eventually_gt_atTop 1] with i hi
        refine ⟨norm_pos_iff.mp (one_pos.trans hi), fun h => ?_⟩
        have : ‖y i + z.1‖ ^ 2 = 1 := by rw [← norm_pow, sub_eq_zero.mp h, norm_one]
        nlinarith
      have den : Tendsto (fun i => (1 - (y i + z.1)⁻¹ ^ 2)⁻¹) l (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℂ))).sub (inv.pow 2)
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
        simpa using this.inv₀ one_ne_zero
      have c1 : Tendsto (fun i => ((y i + z.1) ^ 2 - 1)⁻¹ * ((y i + z.1) * (y i + z.1 - 1))) l (𝓝 1) := by
        have := den.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub inv)
        rw [sub_zero, mul_one] at this
        refine this.congr' ?_
        filter_upwards [ne] with i hi
        obtain ⟨h1, h2⟩ := hi
        have h3 : 1 - (y i + z.1)⁻¹ ^ 2 ≠ 0 := by
          have : 1 - (y i + z.1)⁻¹ ^ 2 = ((y i + z.1) ^ 2 - 1) / (y i + z.1) ^ 2 := by field_simp
          rw [this]
          exact div_ne_zero h2 (pow_ne_zero 2 h1)
        field_simp
      have c2 : Tendsto (fun i => ((y i + z.1) ^ 2 - 1)⁻¹ * (y i + z.1)) l (𝓝 0) := by
        have := den.mul inv
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [ne] with i hi
        obtain ⟨h1, h2⟩ := hi
        have h3 : 1 - (y i + z.1)⁻¹ ^ 2 ≠ 0 := by
          have : 1 - (y i + z.1)⁻¹ ^ 2 = ((y i + z.1) ^ 2 - 1) / (y i + z.1) ^ 2 := by field_simp
          rw [this]
          exact div_ne_zero h2 (pow_ne_zero 2 h1)
        field_simp
      have c4 : Tendsto (fun i => ((y i + z.1) ^ 2 - 1)⁻¹) l (𝓝 0) := by
        have := c2.mul inv
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [ne] with i hi
        obtain ⟨h1, h2⟩ := hi
        rw [mul_assoc, mul_inv_cancel₀ h1, mul_one]
      have c3 : Tendsto (fun i => ((y i + z.1) ^ 2 - 1)⁻¹ * (y i + z.1 - 1)) l (𝓝 0) := by
        have := c2.sub c4
        rw [sub_zero] at this
        refine this.congr fun i => by ring
      have main := ((((ih a b).put ((z, c), d)).smul c1).add (((ih c b).put ((z, a), d)).smul c2)).add
        (((((ih a true).put ((z, c), true)).smul c3).add (((ih c true).put ((z, a), true)).smul c4)).add ((((ih a false).put ((z, c), false)).smul c3).add (((ih c false).put ((z, a), false)).smul c4)))
      have main' := (((ih a b).put ((z, c), d)).smul c1).add (((ih c b).put ((z, a), d)).smul c2)
      have lim : (if a = b then word (((z, c), d) :: r) else 0 : Acts) = (1 : ℂ) • Swaps.put ((z, c), d) (if a = b then word r else 0) + (0 : ℂ) • Swaps.put ((z, a), d) (if c = b then word r else 0) := by
        rw [one_smul, zero_smul, add_zero, ← put_word]
        split_ifs
        · rfl
        · rw [map_zero]
      rw [lim]
      by_cases bd : b = d
      · have e : ∀ i, wipe a b (y i) (word (((z, c), d) :: r)) = _ := fun i => by rw [← put_word, wipe_put, if_pos bd, Fintype.sum_bool, smul_add, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        simp only [e]
        simp only [zero_smul, add_zero] at main ⊢
        exact main
      · have e : ∀ i, wipe a b (y i) (word (((z, c), d) :: r)) = _ := fun i => by rw [← put_word, wipe_put, if_neg bd, add_zero, smul_add, smul_smul, smul_smul]
        simp only [e]
        exact main'

theorem feel_far (a b : Bool) (u : Deep (1 / 2)) : Tendsto (fun w => feel a b w u) (comap (fun w : ℝ => |w|) atTop) (𝓝 (if a = b then u.1 else 0)) := by
  obtain ⟨k, hk, q, _, hq, _⟩ := common u u
  obtain ⟨s, hs⟩ := state_surjective q
  have big : Tendsto (fun w : ℝ => ‖(w : ℂ) * Complex.I + k.1‖) (comap (fun w : ℝ => |w|) atTop) atTop := by
    refine tendsto_atTop_mono (fun w => ?_) (tendsto_atTop_add_const_right _ (-‖k.1‖) tendsto_comap)
    have := norm_sub_norm_le ((w : ℂ) * Complex.I) (-k.1)
    rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have := (wipe_far big s a b).map ((slide k).comp (state : Acts →ₗ[ℂ] Waves))
  have e : ∀ w : ℝ, feel a b w u = (slide k).comp (state : Acts →ₗ[ℂ] Waves) (wipe a b ((w : ℂ) * Complex.I + k.1) s) := fun w => by
    rw [feel_eq a b w u hk hq, ← hs]
    rfl
  simp only [e]
  convert this using 2
  split_ifs
  · rw [← hq, ← hs]; rfl
  · exact (map_zero _).symm

/-- **Long before and long after, space on the axis is flat**, in every state. -/
theorem calm (u v : Deep (1 / 2)) (a b : Bool) : Tendsto (fun w => metric w a b u v) (comap (fun w : ℝ => |w|) atTop) (𝓝 (if a = b then ⟪u.1, v.1⟫_ℂ else 0)) := by
  have : (if a = b then ⟪u.1, v.1⟫_ℂ else 0) = ∑ c, ⟪(if a = c then u.1 else 0 : Waves), (if b = c then v.1 else 0 : Waves)⟫_ℂ := by cases a <;> cases b <;> simp
  rw [this]
  exact tendsto_finset_sum _ fun c _ => (feel_far a c u).inner (feel_far b c v)

/-- What an instant sees of one letter. -/
theorem one_letter (k : Ahead) (a b c d : Bool) (y z : Right) {s : ℂ} (hs : y.1 + z.1 = s) {x : Right} (hx : shifted k z = x) : move k (lower a b y (entry c d z vac)) = (s ^ 2 - 1)⁻¹ • ((s * (s - 1)) • (if a = b then entry c d x vac else 0) + s • (if c = b then entry a d x vac else 0)
    + if b = d then ∑ m, ((s - 1) • (if a = m then entry c m x vac else 0) + if c = m then entry a m x vac else 0) else 0) := by
  rw [exchange, hs]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [lower_vac, move_entry, move_vac, hx]

/-- The point `x` on the real line. -/
def real (x : ℝ) (h : 1 < x) : Right := ⟨x, by rw [Complex.ofReal_re]; linarith⟩

/-- The point half way. -/
noncomputable def middle (x : ℝ) (h : 1 < x) : Right := ⟨(x / 2 : ℝ), by rw [Complex.ofReal_re]; linarith⟩

theorem half_far (x : ℝ) (h : 1 < x) : 1 / 2 < (ahead (x / 2) (by linarith)).1.re := by
  rw [ahead, Complex.ofReal_re]
  linarith

theorem half_twice (x : ℝ) (h : 1 < x) : shifted (ahead (x / 2) (by linarith)) (middle x h) = real x h := Subtype.ext (by simp only [shifted, ahead, real, middle]; push_cast; ring)

theorem crossed_state (x : ℝ) (h : 1 < x) : slide (ahead (x / 2) (by linarith)) (crossed (middle x h)) = crossed (real x h) := by
  have : move (ahead (x / 2) (by linarith)) (entry false true (middle x h) vac) = entry false true (real x h) vac := by rw [move_entry, half_twice, move_vac]
  exact this

theorem crossed_deep (x : ℝ) (h : 1 < x) : crossed (real x h) ∈ Deep (1 / 2) := ⟨ahead (x / 2) (by linarith), half_far x h, _, crossed_state x h⟩

theorem feel_crossed (x : ℝ) (h : 1 < x) (a b : Bool) (w : ℝ) {s : ℂ} (hs : s = w * Complex.I + x) : feel a b w ⟨crossed (real x h), crossed_deep x h⟩ = (s ^ 2 - 1)⁻¹ • ((s * (s - 1)) • (if a = b then create false true (real x h) empty else 0) + s • (if false = b then create a true (real x h) empty else 0)
    + if b = true then ∑ m, ((s - 1) • (if a = m then create false m (real x h) empty else 0) + if false = m then create a m (real x h) empty else 0) else 0) := by
  rw [feel_eq a b w ⟨crossed (real x h), crossed_deep x h⟩ (half_far x h) (crossed_state x h)]
  refine one_letter _ a b false true _ _ ?_ (half_twice x h)
  rw [hs]
  simp only [spot, ahead, middle]
  push_cast
  ring

/-- The overlap of two states with one letter. -/
theorem singles (a b c d : Bool) (y z : Right) : ⟪create a b y empty, create c d z empty⟫_ℂ = ((conj y.1 + z.1) ^ 2 - 1)⁻¹ * ((conj y.1 + z.1) * (conj y.1 + z.1 - 1) * (if a = b then if c = d then 1 else 0 else 0) + (conj y.1 + z.1) * (if c = b then if a = d then 1 else 0 else 0)
    + if b = d then ∑ m, ((conj y.1 + z.1 - 1) * (if a = m then if c = m then 1 else 0 else 0) + if c = m then if a = m then 1 else 0 else 0) else 0) := by
  have one : product vac vac = 1 := by rw [vac, product_state, meet_bare, close_bare]
  have v : ∀ c d, product vac (entry c d z vac) = if c = d then 1 else 0 := fun c d => by
    rw [product_comm, product_entry, lower_vac]
    split_ifs
    · exact one
    · exact map_zero _
  have h : product (back (entry a b y vac)) (entry c d z vac) = product vac (lower a b y.bar (entry c d z vac)) := by rw [back_entry, back_vac, product_entry]
  refine h.trans ?_
  rw [exchange, show y.bar.1 = conj y.1 from rfl]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [lower_vac, v] <;> ring

theorem vacuum_single (c d : Bool) (z : Right) : ⟪empty, create c d z empty⟫_ℂ = if c = d then 1 else 0 := by
  have h : product (back vac) (entry c d z vac) = if c = d then 1 else 0 := by
    rw [back_vac, product_comm, product_entry, lower_vac]
    split_ifs
    · rw [vac, product_state, meet_bare, close_bare]
    · exact map_zero _
  exact h

/-- Flat space with one quantum of the second polarization. -/
noncomputable def passing (x : ℝ) (h : 1 < x) : Deep (1 / 2) := ⟨empty, empty_deep _⟩ + ⟨crossed (real x h), crossed_deep x h⟩

/-- **The wave turns the metric while it passes.** The entry of the matrix that belongs to the twist changes with the instant `w`: it is a sum of two bell curves. -/
theorem wave (x : ℝ) (h : 1 < x) (w : ℝ) : shape w (passing x h) false true = (x - 1) / ((x - 1) ^ 2 + w ^ 2) + (x + 1) / ((x + 1) ^ 2 + w ^ 2) := by
  set s : ℂ := w * Complex.I + x with hs
  have m0 : s - 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp [hs] at this
    linarith
  have p0 : s + 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp [hs] at this
    linarith
  have n0 : s ^ 2 - 1 ≠ 0 := by
    have : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
    rw [this]
    exact mul_ne_zero m0 p0
  have m : metric w false true (passing x h) (passing x h) = s / (s ^ 2 - 1) + conj (s / (s ^ 2 - 1)) := by
    have sw : ∀ d, ⟪create d d (real x h) empty, empty⟫_ℂ = 1 := fun d => by rw [← inner_conj_symm, vacuum_single, if_pos rfl, map_one]
    simp only [metric, passing, feel_add, feel_empty, fun a b => feel_crossed x h a b w hs, Fintype.sum_bool, if_true, reduceCtorEq, if_false, smul_zero, add_zero, zero_add, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_zero_left, inner_zero_right, mul_zero, singles, vacuum_single, sw, map_div₀, map_sub, map_pow, map_one, map_inv₀, map_mul]
    ring
  have half' : s / (s ^ 2 - 1) = ((s - 1)⁻¹ + (s + 1)⁻¹) / 2 := by
    field_simp
    ring
  have re : ∀ y : ℝ, ((w * Complex.I + y : ℂ)⁻¹).re = y / (y ^ 2 + w ^ 2) := fun y => by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  have e1 : s - 1 = w * Complex.I + ((x - 1 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
  have e2 : s + 1 = w * Complex.I + ((x + 1 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
  rw [shape, m, half', Complex.add_re, Complex.conj_re, ← add_halves ((x - 1) / ((x - 1) ^ 2 + w ^ 2) + (x + 1) / ((x + 1) ^ 2 + w ^ 2))]
  have q : (((s - 1)⁻¹ + (s + 1)⁻¹) / 2).re = ((x - 1) / ((x - 1) ^ 2 + w ^ 2) + (x + 1) / ((x + 1) ^ 2 + w ^ 2)) / 2 := by
    have : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [← this, Complex.div_ofReal_re, Complex.add_re, e1, e2, re, re]
  rw [q]

#print axioms Nears.map
#print axioms Nears.put
#print axioms wipe_far
#print axioms feel_far
#print axioms calm
#print axioms one_letter
#print axioms half_far
#print axioms half_twice
#print axioms crossed_state
#print axioms crossed_deep
#print axioms feel_crossed
#print axioms singles
#print axioms vacuum_single
#print axioms wave
end Pulse
