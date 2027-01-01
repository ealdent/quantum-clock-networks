import Shift

/- What is left of an overlap when the points of one state are moved far away, in time or into the half-plane: the product of the two overlaps with the vacuum. -/
namespace Faraway
open Swaps Mirror Weave Entries Relations Shift
open Filter Topology

variable {α : Type*} {l : Filter α}

/-- Combinations of words with points that move by `k i`, with coefficients that have limits. `L` is the limit of the overlap with the vacuum. -/
inductive Drifts (l : Filter α) (k : α → Ahead) : (α → Acts) → ℂ → Prop
  | bare : Drifts l k (fun _ => bare) 1
  | put (z : Right) (c d : Bool) {s : α → Acts} {L : ℂ} : Drifts l k s L → Drifts l k (fun i => put ((shifted (k i) z, c), d) (s i)) (if c = d then L else 0)
  | zero : Drifts l k (fun _ => 0) 0
  | add {r s : α → Acts} {K L : ℂ} : Drifts l k r K → Drifts l k s L → Drifts l k (fun i => r i + s i) (K + L)
  | smul {m : α → ℂ} {M : ℂ} (hm : Tendsto m l (𝓝 M)) {s : α → Acts} {L : ℂ} : Drifts l k s L → Drifts l k (fun i => m i • s i) (M * L)

variable {k : α → Ahead}

theorem far (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) (y : ℂ) (z : Right) : Tendsto (fun i => (y + (shifted (k i) z).1)⁻¹) l (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right l (-‖y + z.1‖) hk)
  have : (k i).1 = y + (shifted (k i) z).1 - (y + z.1) := by simp only [shifted]; ring
  have h := norm_sub_le (y + (shifted (k i) z).1) (y + z.1)
  rw [← this] at h
  linarith

/-- The four coefficients of the exchange rule, for a point far away. -/
theorem coefficients (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) (y : ℂ) (z : Right) :
    Tendsto (fun i => ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * ((y + (shifted (k i) z).1) * (y + (shifted (k i) z).1 - 1))) l (𝓝 1) ∧
    Tendsto (fun i => ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * (y + (shifted (k i) z).1)) l (𝓝 0) ∧
    Tendsto (fun i => ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * (y + (shifted (k i) z).1 - 1)) l (𝓝 0) ∧
    Tendsto (fun i => ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹) l (𝓝 0) := by
  have f := far hk y z
  have ev : ∀ᶠ i in l, y + (shifted (k i) z).1 ≠ 0 := by
    filter_upwards [hk.eventually_gt_atTop ‖y + z.1‖] with i hi e
    have : (k i).1 = -(y + z.1) := by
      simp only [shifted] at e
      linear_combination e
    rw [this, norm_neg] at hi
    exact lt_irrefl _ hi
  have d : Tendsto (fun i => 1 - (y + (shifted (k i) z).1)⁻¹ ^ 2) l (𝓝 1) := by simpa using (f.pow 2).const_sub 1
  have ev' : ∀ᶠ i in l, 1 - (y + (shifted (k i) z).1)⁻¹ ^ 2 ≠ 0 := d.eventually_ne one_ne_zero
  have key : ∀ᶠ i in l, ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ = (y + (shifted (k i) z).1)⁻¹ ^ 2 / (1 - (y + (shifted (k i) z).1)⁻¹ ^ 2) := by
    filter_upwards [ev, ev'] with i a b
    have : (y + (shifted (k i) z).1) ^ 2 - 1 = (y + (shifted (k i) z).1) ^ 2 * (1 - (y + (shifted (k i) z).1)⁻¹ ^ 2) := by field_simp
    rw [this, mul_inv, inv_pow]
    exact (div_eq_mul_inv _ _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t : Tendsto (fun i => (1 - (y + (shifted (k i) z).1)⁻¹) / (1 - (y + (shifted (k i) z).1)⁻¹ ^ 2)) l (𝓝 1) := by simpa using (f.const_sub 1).div d one_ne_zero
    refine t.congr' ?_
    filter_upwards [ev, key] with i a b
    rw [b]
    field_simp
  · have t : Tendsto (fun i => (y + (shifted (k i) z).1)⁻¹ / (1 - (y + (shifted (k i) z).1)⁻¹ ^ 2)) l (𝓝 0) := by simpa using f.div d one_ne_zero
    refine t.congr' ?_
    filter_upwards [ev, key] with i a b
    rw [b]
    field_simp
  · have t : Tendsto (fun i => (y + (shifted (k i) z).1)⁻¹ * (1 - (y + (shifted (k i) z).1)⁻¹) / (1 - (y + (shifted (k i) z).1)⁻¹ ^ 2)) l (𝓝 0) := by simpa using (f.mul (f.const_sub 1)).div d one_ne_zero
    refine t.congr' ?_
    filter_upwards [ev, key] with i a b
    rw [b]
    field_simp
  · have t : Tendsto (fun i => (y + (shifted (k i) z).1)⁻¹ ^ 2 / (1 - (y + (shifted (k i) z).1)⁻¹ ^ 2)) l (𝓝 0) := by simpa using (f.pow 2).div d one_ne_zero
    refine t.congr' ?_
    filter_upwards [key] with i b
    exact b.symm

theorem Drifts.wipe (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) {s : α → Acts} {L : ℂ} (h : Drifts l k s L) : ∀ (a b : Bool) (y : ℂ), Drifts l k (fun i => Entries.wipe a b y (s i)) (if a = b then L else 0) := by
  induction h with
  | bare =>
    intro a b y
    simp only [wipe_bare]
    split_ifs
    · exact Drifts.bare
    · exact Drifts.zero
  | @put z c d s L _ ih =>
    intro a b y
    obtain ⟨c1, c2, c3, c4⟩ := coefficients hk y z
    have e : ∀ i, Entries.wipe a b y (Swaps.put ((shifted (k i) z, c), d) (s i)) =
        (((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * ((y + (shifted (k i) z).1) * (y + (shifted (k i) z).1 - 1))) • Swaps.put ((shifted (k i) z, c), d) (Entries.wipe a b y (s i)) +
        (((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * (y + (shifted (k i) z).1)) • Swaps.put ((shifted (k i) z, a), d) (Entries.wipe c b y (s i)) +
        if b = d then ((((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * (y + (shifted (k i) z).1 - 1)) • Swaps.put ((shifted (k i) z, c), true) (Entries.wipe a true y (s i)) + ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ • Swaps.put ((shifted (k i) z, a), true) (Entries.wipe c true y (s i))) +
          ((((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ * (y + (shifted (k i) z).1 - 1)) • Swaps.put ((shifted (k i) z, c), false) (Entries.wipe a false y (s i)) + ((y + (shifted (k i) z).1) ^ 2 - 1)⁻¹ • Swaps.put ((shifted (k i) z, a), false) (Entries.wipe c false y (s i))) else 0 := fun i => by
      rw [wipe_put, Fintype.sum_bool]
      split_ifs <;> module
    simp only [e]
    have two := (((ih a b y).put z c d).smul c1).add (((ih c b y).put z a d).smul c2)
    by_cases h : b = d
    · simp only [if_pos h]
      have := two.add ((((ih a true y).put z c true).smul c3 |>.add (((ih c true y).put z a true).smul c4)).add (((ih a false y).put z c false).smul c3 |>.add (((ih c false y).put z a false).smul c4)))
      convert this using 1
      simp only [zero_mul, add_zero, one_mul]
      split_ifs <;> rfl
    · simp only [if_neg h]
      convert two.add Drifts.zero using 1
      simp only [zero_mul, add_zero, one_mul]
      split_ifs <;> rfl
  | zero => intro a b y; simp only [map_zero, ite_self]; exact Drifts.zero
  | @add r s K L _ _ h h' =>
    intro a b y
    have : (if a = b then K + L else 0) = (if a = b then K else 0) + if a = b then L else 0 := by split_ifs <;> simp
    rw [this]
    simp only [map_add]
    exact (h a b y).add (h' a b y)
  | @smul m M hm s L _ h =>
    intro a b y
    have : (if a = b then M * L else 0) = M * if a = b then L else 0 := by split_ifs <;> simp
    rw [this]
    simp only [map_smul]
    exact (h a b y).smul hm

theorem Drifts.close {s : α → Acts} {L : ℂ} (h : Drifts l k s L) : Tendsto (fun i => Entries.close (s i)) l (𝓝 L) := by
  induction h with
  | bare => simp only [close_bare]; exact tendsto_const_nhds
  | put z c d _ ih =>
    simp only [close_put]
    split_ifs
    · exact ih
    · exact tendsto_const_nhds
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add _ _ h h' => simp only [map_add]; exact h.add h'
  | smul hm _ h => simp only [map_smul, smul_eq_mul]; exact hm.mul h

theorem Drifts.meet (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) (u : Word Place) : ∀ {s : α → Acts} {L : ℂ}, Drifts l k s L → Tendsto (fun i => Entries.meet (word u) (s i)) l (𝓝 (Entries.close (word u) * L)) := by
  induction u with
  | nil =>
    intro s L h
    have : ∀ i, Entries.meet (word []) (s i) = Entries.close (s i) := fun i => meet_bare _
    simp only [this, show Entries.close (word []) = 1 from close_bare, one_mul]
    exact h.close
  | cons p u ih =>
    obtain ⟨⟨y, a⟩, b⟩ := p
    intro s L h
    simp only [← put_word, meet_put, close_put]
    have := ih (h.wipe hk a b y.1)
    split_ifs at this ⊢
    · exact this
    · simpa using this

theorem shift_drifts (s : Acts) : Drifts l k (fun i => shift (k i) s) (close s) := by
  induction s using every with
  | zero => simp only [map_zero]; exact Drifts.zero
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | mul a x hx => simp only [map_smul, smul_eq_mul]; exact hx.smul tendsto_const_nhds
  | one w =>
    induction w with
    | nil =>
      have : ∀ i, shift (k i) (word []) = (bare : Acts) := fun i => shift_bare _
      simp only [this, show close (word []) = 1 from close_bare]
      exact Drifts.bare
    | cons p r ih =>
      obtain ⟨⟨z, a⟩, b⟩ := p
      simp only [← put_word, shift_put, close_put]
      exact ih.put z a b

/-- **Far away, an overlap is the product of the overlaps with the vacuum.** -/
theorem meet_far (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) (s t : Acts) : Tendsto (fun i => meet s (shift (k i) t)) l (𝓝 (close s * close t)) := by
  induction s using every with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]; exact tendsto_const_nhds
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul]; exact hx.add hy
  | mul a x hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]; exact hx.const_mul a
  | one u => exact (shift_drifts t).meet hk u

theorem product_far (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) (q r : State) : Tendsto (fun i => product q (move (k i) r)) l (𝓝 (product q vac * product vac r)) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  have := meet_far hk s t
  rwa [← meet_bare, ← meet_bare, meet_comm bare s] at this

#print axioms far
#print axioms coefficients
#print axioms Drifts.wipe
#print axioms Drifts.close
#print axioms Drifts.meet
#print axioms shift_drifts
#print axioms meet_far
#print axioms product_far
end Faraway
