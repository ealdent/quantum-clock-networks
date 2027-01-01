import Averages
import Pulse

/- **The watch on the axis.** For a watch that rests on the axis, the square of its rate, compared with the time `τ` of the theory, is a diagonal entry of the matrix `M(τ)`. So its rate is a quantum quantity. Here it is proved that it has a positive mean value in every state and the mean value one in empty space. But even in empty space it is not sharp. -/
namespace Watch
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Pulse Meek Window Observe Averages
open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

/-- The mean value of the square of the watch's rate at the instant `w`. -/
noncomputable def rate (w : ℝ) (u : Deep (1 / 2)) : ℝ := shape w u false false

/-- **The watch always runs**: the mean square of its rate is positive in every state, at every instant. -/
theorem runs (w : ℝ) (u : Deep (1 / 2)) (deep : u.1 ∈ Deep (3 / 2)) (u0 : u ≠ 0) : 0 < rate w u := by
  have h := shape_pos w u deep u0 (x := fun a => if a then 0 else 1) fun e => by simpa using congrFun e false
  simpa [rate] using h

/-- **In empty space its mean value is one at all times.** -/
theorem even (w : ℝ) : rate w ⟨empty, empty_deep _⟩ = 1 := by rw [rate, flat, if_pos rfl]

theorem letter_state (a b : Bool) (x : ℝ) (h : 1 < x) : slide (ahead (x / 2) (by linarith)) (create a b (middle x h) empty) = create a b (real x h) empty := by
  have : move (ahead (x / 2) (by linarith)) (entry a b (middle x h) vac) = entry a b (real x h) vac := by rw [move_entry, half_twice, move_vac]
  exact this

theorem letter_deep (a b : Bool) (x : ℝ) (h : 1 < x) : create a b (real x h) empty ∈ Deep (1 / 2) := ⟨ahead (x / 2) (by linarith), half_far x h, _, letter_state a b x h⟩

/-- What a wave tells an instant. -/
noncomputable def tone (a b : Bool) (s : ℂ) : ℂ := if a = b then (s - 1)⁻¹ else s / (s ^ 2 - 1)

theorem tone_pos (a b : Bool) {x : ℝ} (h : 1 < x) (w : ℝ) : 0 < (tone a b (w * Complex.I + x)).re := by
  have re : ∀ y : ℝ, 0 < y → 0 < ((w * Complex.I + y : ℂ)⁻¹).re := fun y y0 => by
    rw [Complex.inv_re]
    have r : (w * Complex.I + y : ℂ).re = y := by simp
    rw [r]
    refine div_pos y0 (Complex.normSq_pos.mpr fun e => ?_)
    rw [e, Complex.zero_re] at r
    exact y0.ne r
  have e1 : (w * Complex.I + x : ℂ) - 1 = w * Complex.I + ((x - 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (w * Complex.I + x : ℂ) + 1 = w * Complex.I + ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  have p1 := re (x - 1) (by linarith)
  have p2 := re (x + 1) (by linarith)
  rw [← e1] at p1
  rw [← e2] at p2
  rw [tone]
  split_ifs
  · exact p1
  · have m0 : (w * Complex.I + x : ℂ) - 1 ≠ 0 := fun e => by rw [e] at p1; simp at p1
    have p0 : (w * Complex.I + x : ℂ) + 1 ≠ 0 := fun e => by rw [e] at p2; simp at p2
    have n0 : (w * Complex.I + x : ℂ) ^ 2 - 1 ≠ 0 := by
      rw [show (w * Complex.I + x : ℂ) ^ 2 - 1 = ((w * Complex.I + x : ℂ) - 1) * ((w * Complex.I + x : ℂ) + 1) by ring]
      exact mul_ne_zero m0 p0
    have half' : (w * Complex.I + x : ℂ) / ((w * Complex.I + x : ℂ) ^ 2 - 1) = (((w * Complex.I + x : ℂ) - 1)⁻¹ + ((w * Complex.I + x : ℂ) + 1)⁻¹) / 2 := by
      field_simp
      ring
    have two : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [half', ← two, Complex.div_ofReal_re, Complex.add_re]
    linarith

/-- One wave, without its share of empty space. -/
noncomputable def ripple (a b : Bool) (x : ℝ) (h : 1 < x) : Deep (1 / 2) := ⟨create a b (real x h) empty, letter_deep a b x h⟩ + (if a = b then (-1 : ℂ) else 0) • ⟨empty, empty_deep _⟩

theorem ripple_empty (a b : Bool) (x : ℝ) (h : 1 < x) : ⟪(ripple a b x h).1, empty⟫_ℂ = 0 := by
  have one : ⟪empty, empty⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, empty_length]; simp
  have e : (ripple a b x h).1 = create a b (real x h) empty + (if a = b then (-1 : ℂ) else 0) • empty := rfl
  rw [e, inner_add_left, inner_smul_left, one, ← inner_conj_symm, vacuum_single]
  split_ifs <;> simp

theorem ripple_seen (a b : Bool) (x : ℝ) (h : 1 < x) (w : ℝ) : metric w a b (ripple a b x h) ⟨empty, empty_deep _⟩ = conj (tone a b (w * Complex.I + x)) := by
  have one : ⟪empty, empty⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, empty_length]; simp
  have sw : ∀ c d, ⟪create c d (real x h) empty, empty⟫_ℂ = if c = d then 1 else 0 := fun c d => by
    rw [← inner_conj_symm, vacuum_single]
    split_ifs <;> simp
  have p := tone_pos true true h w
  have q := tone_pos true false h w
  simp only [tone, if_true, reduceCtorEq, if_false] at p q
  set s : ℂ := w * Complex.I + x with hs
  have m0 : s - 1 ≠ 0 := fun e => by rw [e] at p; simp at p
  have n0 : s ^ 2 - 1 ≠ 0 := fun e => by rw [e] at q; simp at q
  have f : ∀ c, feel a c w ⟨create a b (real x h) empty, letter_deep a b x h⟩ = (s ^ 2 - 1)⁻¹ • ((s * (s - 1)) • (if a = c then create a b (real x h) empty else 0) + s • (if a = c then create a b (real x h) empty else 0)
    + if c = b then ∑ m, ((s - 1) • (if a = m then create a m (real x h) empty else 0) + if a = m then create a m (real x h) empty else 0) else 0) := fun c => by
    rw [feel_eq a c w ⟨create a b (real x h) empty, letter_deep a b x h⟩ (half_far x h) (letter_state a b x h)]
    refine one_letter _ a c a b _ _ ?_ (half_twice x h)
    rw [hs]
    simp only [spot, ahead, middle]
    push_cast
    ring
  simp only [metric, ripple, feel_add, feel_smul, feel_empty, f]
  have c0 : conj s ^ 2 - 1 ≠ 0 := fun e => n0 (by have := congrArg conj e; simpa using this)
  have c1 : conj s - 1 ≠ 0 := fun e => m0 (by have := congrArg conj e; simpa using this)
  cases a <;> cases b <;> simp [tone, inner_add_left, inner_smul_left, sw, one] <;> field_simp <;> ring

/-- The states of empty space among those of the averages. -/
noncomputable def nothing : Deep (3 / 2) := ⟨empty, empty_deep _⟩

/-- **Even in empty space the geometry is not sharp.** Average the matrix over any bell curve in time: empty space is not an eigenstate of any of its entries. This holds for the rate of the watch, too. -/
theorem restless {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) (k : ℂ) : average hb c a a' nothing ≠ k • among (wide nothing) := fun e => by
  let v := ripple a a' 2 one_lt_two
  have i : ⟪among v, average hb c a a' nothing⟫_ℂ = 0 := by
    rw [e, inner_smul_right]
    have : ⟪among v, among (wide nothing)⟫_ℂ = 0 := (among.inner_map_map v (wide nothing)).trans (ripple_empty a a' 2 one_lt_two)
    rw [this, mul_zero]
  obtain ⟨C, hC⟩ := mean_bounded hb c a a' nothing
  have int := (hC v).1
  rw [average_inner, mean] at i
  have r := congrArg Complex.re i
  have m : ∀ w : ℝ, ((bell b c w : ℂ) * metric w a a' v (wide nothing)).re = bell b c w * (tone a a' (w * Complex.I + (2 : ℝ))).re := fun w => by
    have : metric w a a' v (wide nothing) = conj (tone a a' (w * Complex.I + (2 : ℝ))) := ripple_seen a a' 2 one_lt_two w
    rw [this, Complex.re_ofReal_mul, Complex.conj_re]
  have pos : ∀ w : ℝ, 0 < bell b c w * (tone a a' (w * Complex.I + (2 : ℝ))).re := fun w => mul_pos (bell_pos _ _ _) (tone_pos a a' one_lt_two w)
  have ir : Integrable fun w : ℝ => bell b c w * (tone a a' (w * Complex.I + (2 : ℝ))).re := (Complex.reCLM.integrable_comp int).congr (Eventually.of_forall m)
  have big : 0 < ∫ w : ℝ, bell b c w * (tone a a' (w * Complex.I + (2 : ℝ))).re := by
    rw [integral_pos_iff_support_of_nonneg (fun w => (pos w).le) ir, show Function.support (fun w : ℝ => bell b c w * (tone a a' (w * Complex.I + (2 : ℝ))).re) = Set.univ from Set.eq_univ_of_forall fun w => (pos w).ne']
    simp
  have s : (∫ w : ℝ, (bell b c w : ℂ) * metric w a a' v (wide nothing)).re = ∫ w : ℝ, bell b c w * (tone a a' (w * Complex.I + (2 : ℝ))).re := by
    refine (Complex.reCLM.integral_comp_comm int).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall m)
  rw [s, Complex.zero_re] at r
  exact big.ne' r

/-- **The spread of the watch's rate in empty space**: the mean of the square of the average is larger than the square of its mean. -/
theorem uneven {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) : ‖⟪among (wide nothing), average hb c a a' nothing⟫_ℂ‖ < ‖average hb c a a' nothing‖ := by
  have n : ‖among (wide nothing)‖ = 1 := (among.norm_map _).trans empty_length
  have o : ⟪among (wide nothing), among (wide nothing)⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n]; simp
  have le := norm_inner_le_norm (𝕜 := ℂ) (among (wide nothing)) (average hb c a a' nothing)
  rw [n, one_mul] at le
  refine lt_of_le_of_ne le fun e => ?_
  have h : among (wide nothing) ≠ 0 := fun z => by rw [z, norm_zero] at n; exact zero_ne_one n
  have z : average hb c a a' nothing ≠ 0 := fun z => restless hb c a a' 0 (z.trans (zero_smul ℂ _).symm)
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) h z).mp (by rw [n, one_mul]; exact e)
  exact restless hb c a a' r hr

#print axioms runs
#print axioms even
#print axioms letter_state
#print axioms letter_deep
#print axioms tone_pos
#print axioms ripple_empty
#print axioms ripple_seen
#print axioms restless
#print axioms uneven
end Watch
