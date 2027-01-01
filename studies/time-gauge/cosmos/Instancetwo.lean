import Tworeadings

/- **One example of two questions that do not commute, with a step between them.**

`Tworeadings.two_readings` gives the weights `‖P₂ b (… (P₁ a (… z₀)))‖²` for any matter, any steps and any two questions. This file writes down the smallest example and checks in numbers that these weights are not the ones of the second question alone, and not the ones of the other order.

The matter has two states. The first question `spot` asks in which of the two states it is. The second question `side` asks whether it is in their sum or in their difference. Each step `flip` turns the sign of the second state. The matter starts in the sum `plus`, which has the length squared `2`. The first question is asked at the step `1`, the second one at the step `2`.

**What is proved.**
* `spot_q`, `side_q`, `differ`: these are two questions in the sense of `Twomemories.Question`, and they do not commute.
* `without_first`: if only the second question is asked, the answer `0` has the whole weight `2`.
* `with_first`: if the first answer is written down before, the answer `0` to the second question has the weight `1`, half of the whole, whatever the first answer was.
* `other_order`: in the other order the second answer `0` would have the weight `0`.
* `memories_with`, `memories_without`: the same two numbers as weights of what the memories of `Twomemories.recording` show. Without the first question means a first question with one answer.
* `side_plus`, `only_plus`: the question `side 0` leaves the start as it is, and what it leaves as it is, is a multiple of the start. `Universetwo` needs this.

**What this does not show.** No universe is written down here. That is done in `Universetwo`. -/
namespace Instancetwo
open scoped InnerProductSpace
open Twomemories
open Clockacts (done done_zero done_next)

/-- The matter: two states. -/
abbrev Two := EuclideanSpace ℂ (Fin 2)

/-- The part of a state along `v`, if `c` times the length squared of `v` is one. -/
noncomputable def ray (c : ℝ) (v : Two) : Two →L[ℂ] Two := (c : ℂ) • (innerSL ℂ v).smulRight v

theorem ray_at (c : ℝ) (v x : Two) : ray c v x = ((c : ℂ) * ⟪v, x⟫_ℂ) • v := by
  show (c : ℂ) • ⟪v, x⟫_ℂ • v = _
  rw [smul_smul]

/-- Two orthogonal vectors of the same length that span the matter give a question. -/
theorem rays {c : ℝ} {v : Fin 2 → Two} (orth : ∀ a b, (c : ℂ) * ⟪v a, v b⟫_ℂ = if a = b then 1 else 0) (full : ∀ x, ∑ a, ((c : ℂ) * ⟪v a, x⟫_ℂ) • v a = x) : Question fun a => ray c (v a) where
  self a x y := by
    rw [ray_at, ray_at, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  twice a b x := by
    rw [ray_at, ray_at, inner_smul_right]
    have e : (c : ℂ) * ((c : ℂ) * ⟪v b, x⟫_ℂ * ⟪v a, v b⟫_ℂ) = (c : ℂ) * ⟪v b, x⟫_ℂ * ((c : ℂ) * ⟪v a, v b⟫_ℂ) := by ring
    rw [e, orth]
    split_ifs with h
    · rw [mul_one, h]
    · rw [mul_zero, zero_smul]
  all x := by
    simp only [ray_at]
    exact full x

/-- The two states. -/
noncomputable def state (a : Fin 2) : Two := EuclideanSpace.single a 1

/-- Their sum and their difference. -/
noncomputable def mix (b : Fin 2) : Two := state 0 + (if b = 0 then (1 : ℂ) else -1) • state 1

/-- The start: the sum of the two states. -/
noncomputable def plus : Two := mix 0

/-- **The first question**: in which of the two states is the matter? -/
noncomputable def spot (a : Fin 2) : Two →L[ℂ] Two := ray 1 (state a)

/-- **The second question**: is it in the sum or in the difference? -/
noncomputable def side (b : Fin 2) : Two →L[ℂ] Two := ray (1 / 2) (mix b)

theorem state_at (a i : Fin 2) : state a i = if i = a then 1 else 0 := EuclideanSpace.single_apply a 1 i

theorem mix_at (b i : Fin 2) : mix b i = if i = 0 then 1 else if b = 0 then 1 else -1 := by
  show state 0 i + (if b = 0 then (1 : ℂ) else -1) * state 1 i = _
  rw [state_at, state_at]
  fin_cases i <;> simp

theorem inner_at (x y : Two) : ⟪x, y⟫_ℂ = (starRingEnd ℂ) (x 0) * y 0 + (starRingEnd ℂ) (x 1) * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply]
  ring

theorem norm_at (x : Two) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem spot_at (a : Fin 2) (x : Two) (i : Fin 2) : spot a x i = if i = a then x a else 0 := by
  rw [spot, ray_at, PiLp.smul_apply, state_at, inner_at, state_at, state_at]
  fin_cases a <;> fin_cases i <;> simp

theorem side_at (b : Fin 2) (x : Two) (i : Fin 2) : side b x i = (x 0 + (if b = 0 then 1 else -1) * x 1) / 2 * if i = 0 then 1 else if b = 0 then 1 else -1 := by
  rw [side, ray_at, PiLp.smul_apply, mix_at, inner_at, mix_at, mix_at]
  fin_cases b <;> fin_cases i <;> simp <;> ring

theorem spot_q : Question spot := by
  refine rays (fun a b => ?_) fun x => PiLp.ext fun i => ?_
  · rw [inner_at, state_at, state_at, state_at, state_at]
    fin_cases a <;> fin_cases b <;> simp
  · rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, inner_at, inner_at]
    simp only [state_at]
    fin_cases i <;> simp

theorem side_q : Question side := by
  refine rays (fun a b => ?_) fun x => PiLp.ext fun i => ?_
  · rw [inner_at, mix_at, mix_at, mix_at, mix_at]
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  · rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, inner_at, inner_at]
    simp only [mix_at]
    fin_cases i <;> simp <;> ring

/-- **The two questions do not commute.** -/
theorem differ : spot 0 ∘L side 0 ≠ side 0 ∘L spot 0 := fun h => by
  have e := congrArg (fun A : Two →L[ℂ] Two => A (state 0) 1) h
  simp only [ContinuousLinearMap.comp_apply, spot_at, side_at, state_at] at e
  norm_num at e

/-- **The step**: the sign of the second state is turned. -/
noncomputable def flip : Two ≃ₗᵢ[ℂ] Two := LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 => if i = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ

theorem flip_at (x : Two) (i : Fin 2) : flip x i = if i = 0 then x 0 else -x 1 := by
  show (if i = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ) (x i) = _
  fin_cases i <;> simp

/-- One step, and the step from the first question to the second one. -/
theorem one (x : Two) : done (fun _ => flip) 1 x = flip x := done_next (fun _ => flip) 0 x

theorem two (x : Two) : done (fun _ => flip) 2 x = flip (flip x) := by
  have h := done_next (fun _ => flip) 1 x
  rwa [one] at h

theorem next (x : Two) : between (fun _ => flip) 1 2 x = flip x := by
  have h := between_next (fun _ => flip) 1 1 x
  rwa [between_none] at h

theorem plus_at (i : Fin 2) : plus i = 1 := by
  rw [plus, mix_at]
  fin_cases i <;> simp

/-- The start has the length squared `2`. -/
theorem plus_norm : ‖plus‖ ^ 2 = 2 := by
  rw [norm_at, plus_at, plus_at]
  norm_num

/-- **Only the second question.** After the two steps the matter is in the sum again, and the answer `0` has the whole weight. -/
theorem without_first : ‖side 0 (done (fun _ => flip) 2 plus)‖ ^ 2 = 2 := by
  rw [two, norm_at]
  simp only [side_at, flip_at, plus_at]
  norm_num

/-- **The first answer is written down before.** Then the answer `0` to the second question has the weight `1 / 2` after each first answer, so half of the whole weight together. -/
theorem with_first (a : Fin 2) : ‖side 0 (between (fun _ => flip) 1 2 (spot a (done (fun _ => flip) 1 plus)))‖ ^ 2 = 1 / 2 := by
  rw [next, one, norm_at]
  simp only [side_at, flip_at, spot_at, plus_at]
  fin_cases a <;> norm_num

/-- **The order counts.** If the question `side` came first and `spot` second, the answer `0` to `side` would have the weight zero. -/
theorem other_order (a : Fin 2) : ‖spot a (between (fun _ => flip) 1 2 (side 0 (done (fun _ => flip) 1 plus)))‖ ^ 2 = 0 := by
  rw [next, one, norm_at]
  simp only [side_at, flip_at, spot_at, plus_at]
  fin_cases a <;> norm_num

/-! ### The same numbers as what the memories show -/

/-- **With the first question** the memories show the first answer `a` and the second answer `0` with the weight `1 / 2` each, from the step `2` on. -/
theorem memories_with {i : ℤ} (h : 2 ≤ i) (a : Fin 2) : ‖done (recording (fun _ => flip) spot_q side_q 1 2) i (blank 2 2 Two plus) (a.succ, 1)‖ ^ 2 = 1 / 2 := by
  rw [← with_first a]
  exact congrArg (· ^ 2) (shows_both (fun _ => flip) spot_q side_q one_pos one_lt_two h plus a 0)

/-- A first question with one answer asks nothing. -/
theorem none_q : Question fun _ : Fin 1 => ContinuousLinearMap.id ℂ Two where
  self _ _ _ := rfl
  twice a b u := by rw [if_pos (Subsingleton.elim a b)]; rfl
  all u := by simp

/-- **Without the first question** the second memory shows the answer `0` with the whole weight `2`. -/
theorem memories_without {i : ℤ} (h : 2 ≤ i) : ‖done (recording (fun _ => flip) none_q side_q 1 2) i (blank 1 2 Two plus) (1, 1)‖ ^ 2 = 2 := by
  rw [← without_first]
  have e := shows_both (fun _ => flip) none_q side_q one_pos one_lt_two h plus 0 0
  rw [ContinuousLinearMap.id_apply, between_done] at e
  exact congrArg (· ^ 2) e

/-- **What is a multiple of the start stays one.** `side 0` leaves the start as it is, and everything that it leaves as it is, is a multiple of the start. -/
theorem side_plus : side 0 plus = plus := PiLp.ext fun i => by
  rw [side_at, plus_at, plus_at, plus_at]
  fin_cases i <;> norm_num

theorem only_plus {x : Two} (h : side 0 x = x) : ∃ c : ℂ, x = c • plus := ⟨x 0, PiLp.ext fun i => by
  have e₀ := congrArg (fun x : Two => x 0) h
  have e₁ := congrArg (fun x : Two => x 1) h
  simp only [side_at] at e₀ e₁
  have same : x 1 = x 0 := e₁.symm.trans (Eq.trans (by norm_num) e₀)
  rw [PiLp.smul_apply, plus_at, smul_eq_mul, mul_one]
  fin_cases i
  · rfl
  · exact same⟩

#print axioms ray_at
#print axioms rays
#print axioms state_at
#print axioms mix_at
#print axioms inner_at
#print axioms norm_at
#print axioms spot_at
#print axioms side_at
#print axioms spot_q
#print axioms side_q
#print axioms differ
#print axioms flip_at
#print axioms one
#print axioms two
#print axioms next
#print axioms plus_at
#print axioms plus_norm
#print axioms without_first
#print axioms with_first
#print axioms other_order
#print axioms memories_with
#print axioms none_q
#print axioms memories_without
#print axioms side_plus
#print axioms only_plus
end Instancetwo
