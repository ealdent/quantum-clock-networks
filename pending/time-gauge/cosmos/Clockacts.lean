import Evenclock

/- **A clock that acts on what stands beside it.**

In `Clockticks.ticks` the clock does not act on the rest, so nothing can happen to the rest at a given mark. Here an energy of clock and rest together is made in which the clock acts. At each mark of the clock a given unitary step is done to the rest.

**What is proved.** The clock has `q` steps of the length `σ` in one turn and `p` levels for each step (`Evenclock`). `J i` is what is to have happened to the rest up to the step `i`.
* `writes`: a unitary of clock and rest that does `J i` to the rest if the clock shows the mark `i σ` (`writes_hand`, `writes_showing`). It leaves the clock that is set to zero as it is, if `J 0` is the identity (`writes_set`).
* `energy`: the energy of the clock alone, seen through this unitary. It is bounded and self-adjoint (`energy_self`). It is made from `q`, `p`, `σ` and `J` only. At the finer marks between `i σ` and `(i + 1) σ` the unitary is the one of a step next to it (`lap`).
* `going`, `going_moves`: the movement that belongs to this energy. `one_step`: in the time `σ` it takes the clock from the mark `i σ` to the mark `(i + 1) σ`, and the rest from `J i` to `J (i + 1)`.
* `done`: every sequence of steps `W i` can be had. `J = done W` does `W 1`, …, `W i` one after the other (`done_next`).

The unitary is the one that belongs to Feynman's quantum computer with a clock (1985). The energy is not his: in his energy the clock goes from one mark to the next, and here the energy of the clock joins all marks.

**What this does not show.** The energy is made for this purpose. It is not the energy of a known clock, and it can join parts of clock and rest in a way that no known force does. The clock is ideal: what it does to the rest does not disturb it. -/
namespace Clockacts
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks Evenclock
open Samemark (first)
open Fieldenergy (join)

universe u

section clock
variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} {ω : ℝ}

/-! ### What has happened up to a step -/

/-- **What has happened to the rest up to the step `i`.** The step number `i` is `W i`. Up to the step `i > 0` the rest has gone through `W 1`, then `W 2`, and so on up to `W i`. Before the step zero the steps `W 0`, `W (-1)`, … are undone. -/
noncomputable def done (W : ℤ → Y ≃ₗᵢ[ℂ] Y) : ℤ → Y ≃ₗᵢ[ℂ] Y
  | .ofNat i => Nat.rec (LinearIsometryEquiv.refl ℂ Y) (fun k d => d.trans (W (k + 1))) i
  | .negSucc i => Nat.rec (W 0).symm (fun k d => d.trans (W (-(k + 1))).symm) i

/-- At the step zero nothing has happened. -/
theorem done_zero (W : ℤ → Y ≃ₗᵢ[ℂ] Y) (y : Y) : done W 0 y = y := rfl

/-- **One step more**: `W (i + 1)` is done after all that happened up to the step `i`. -/
theorem done_next (W : ℤ → Y ≃ₗᵢ[ℂ] Y) (i : ℤ) (y : Y) : done W (i + 1) y = W (i + 1) (done W i y) := by
  rcases i with i | i
  · rfl
  · rcases i with _ | i
    · show y = W (-1 + 1) ((W 0).symm y)
      rw [show (-1 + 1 : ℤ) = 0 from rfl, LinearIsometryEquiv.apply_symm_apply]
    · have e : Int.negSucc (i + 1) + 1 = Int.negSucc i := by omega
      rw [e]
      show done W (Int.negSucc i) y = W (Int.negSucc i) ((W (-((i : ℤ) + 1))).symm (done W (Int.negSucc i) y))
      rw [show -((i : ℤ) + 1) = Int.negSucc i by omega, LinearIsometryEquiv.apply_symm_apply]

/-! ### The clock acts on the rest -/

/-- The unitary that does `E j` to the rest if the clock shows the mark number `j`. -/
noncomputable def act (m0 : m ≠ 0) (ω0 : ω ≠ 0) (E : Fin m → Y ≃ₗᵢ[ℂ] Y) : Both m Y ≃ₗᵢ[ℂ] Both m Y :=
  (frame Y m0 ω0).trans ((LinearIsometryEquiv.piLpCongrRight 2 E).trans (frame Y m0 ω0).symm)

/-- If the clock shows the mark number `j` afterwards, the rest is what it was at this mark, moved by `E j`. -/
theorem act_hand (m0 : m ≠ 0) (ω0 : ω ≠ 0) (E : Fin m → Y ≃ₗᵢ[ℂ] Y) (w : Both m Y) (j : Fin m) : hand Y m ω (mark m ω (j : ℕ)) (act m0 ω0 E w) = E j (hand Y m ω (mark m ω (j : ℕ)) w) := by
  have h : frame Y m0 ω0 (act m0 ω0 E w) = LinearIsometryEquiv.piLpCongrRight 2 E (frame Y m0 ω0 w) := (frame Y m0 ω0).apply_symm_apply _
  exact congrArg (fun u : Both m Y => u j) h

/-- A clock that shows the mark number `j` beside `y` still shows it afterwards, beside `E j y`. -/
theorem act_showing (m0 : m ≠ 0) (ω0 : ω ≠ 0) (E : Fin m → Y ≃ₗᵢ[ℂ] Y) (y : Y) (j : Fin m) : act m0 ω0 E (showing Y m ω (mark m ω (j : ℕ)) y) = showing Y m ω (mark m ω (j : ℕ)) (E j y) := by
  refine frame_ext m0 ω0 fun i => ?_
  rw [act_hand, hand_showing, hand_showing, apart m0 ω0]
  split_ifs with h
  · rw [h, one_smul, one_smul]
  · rw [zero_smul, zero_smul, map_zero]

/-- The step to which the mark number `n` of `q` belongs: the nearest way around the clock, forward or backward. -/
def lap (q n : ℕ) : ℤ := if 2 * n < q then n else (n : ℤ) - q

/-- The clock has `q` steps of the length `σ` in one turn, and each step has `p` smaller ones. If it shows the step `i`, the unitary does `J i` to the rest. -/
noncomputable def writes {q p : ℕ} (q0 : 0 < q) (p0 : 0 < p) {σ : ℝ} (σ0 : 0 < σ) (J : ℤ → Y ≃ₗᵢ[ℂ] Y) : Both (q * p) Y ≃ₗᵢ[ℂ] Both (q * p) Y :=
  act (Nat.mul_pos q0 p0).ne' (rate_pos q0 σ0).ne' fun j : Fin (q * p) => J (lap q (j / p))

/-- The step `i` is one of the marks, and it is the step that belongs to this mark. -/
theorem step_mark {q p : ℕ} (q0 : 0 < q) (p0 : 0 < p) {i : ℤ} (h : 2 * |i| < q) : ∃ j : Fin (q * p), lap q (j / p) = i ∧ ∃ l : ℤ, i * p = ((j : ℕ) : ℤ) + (q * p : ℕ) * l := by
  have h₁ := (abs_lt.mp (by omega : |i| < q)).1
  rcases le_or_gt 0 i with i0 | i0
  · rw [abs_of_nonneg i0] at h
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le i0
    refine ⟨⟨n * p, Nat.mul_lt_mul_of_pos_right (by omega) p0⟩, ?_, 0, by push_cast; ring⟩
    simp only [Nat.mul_div_cancel _ p0]
    rw [lap, if_pos (by omega)]
  · rw [abs_of_neg i0] at h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i + q)
    refine ⟨⟨n * p, Nat.mul_lt_mul_of_pos_right (by omega) p0⟩, ?_, -1, ?_⟩
    · simp only [Nat.mul_div_cancel _ p0]
      rw [lap, if_neg (by omega)]
      omega
    · have e : (i + q) * p = (n : ℤ) * p := by rw [hn]
      push_cast
      linarith

section steps
variable {q p : ℕ} (q0 : 0 < q) (p0 : 0 < p) {σ : ℝ} (σ0 : 0 < σ) (J : ℤ → Y ≃ₗᵢ[ℂ] Y)

/-- **At the mark `i σ` the rest is moved by `J i`.** -/
theorem writes_hand {i : ℤ} (h : 2 * |i| < q) (w : Both (q * p) Y) : hand Y (q * p) (rate q σ) (i * σ) (writes q0 p0 σ0 J w) = J i (hand Y (q * p) (rate q σ) (i * σ) w) := by
  obtain ⟨j, e, l, hl⟩ := step_mark q0 p0 h
  rw [← mark_is q0 p0 σ0, hl, hand_round (Nat.mul_pos q0 p0).ne' (rate_pos q0 σ0).ne', writes, act_hand, e]

/-- The same for a clock that shows the mark `i σ`. -/
theorem writes_showing {i : ℤ} (h : 2 * |i| < q) (y : Y) : writes q0 p0 σ0 J (showing Y (q * p) (rate q σ) (i * σ) y) = showing Y (q * p) (rate q σ) (i * σ) (J i y) := by
  obtain ⟨j, e, l, hl⟩ := step_mark q0 p0 h
  rw [← mark_is q0 p0 σ0, hl, showing_round (Nat.mul_pos q0 p0).ne' (rate_pos q0 σ0).ne', writes, act_showing, e]

/-- A clock that is set to zero is left as it is, if nothing happens at the step zero. -/
theorem writes_set (J0 : ∀ y, J 0 y = y) (y : Y) : writes q0 p0 σ0 J (set (q * p) y) = set (q * p) y := by
  have h := writes_showing q0 p0 σ0 J (i := 0) (by simpa using q0) y
  rwa [Int.cast_zero, zero_mul, showing_zero, showing_zero, J0] at h

/-- **The energy of clock and rest together.** It is the energy of the clock alone, seen through the unitary `writes`. So it is bounded, and in it the clock acts on the rest. It is made from the clock and from what is to happen, and from nothing else. -/
noncomputable def energy : Both (q * p) Y →L[ℂ] Both (q * p) Y :=
  ((writes q0 p0 σ0 J).toContinuousLinearEquiv : Both (q * p) Y →L[ℂ] Both (q * p) Y) ∘L joint (q * p) (0 : Y →L[ℂ] Y) (rate q σ) ∘L ((writes q0 p0 σ0 J).symm.toContinuousLinearEquiv : Both (q * p) Y →L[ℂ] Both (q * p) Y)

theorem energy_at (w : Both (q * p) Y) : energy q0 p0 σ0 J w = writes q0 p0 σ0 J (joint (q * p) (0 : Y →L[ℂ] Y) (rate q σ) ((writes q0 p0 σ0 J).symm w)) := rfl

/-- The unitary takes the energy of the clock alone to this energy. -/
theorem energy_writes (w : Both (q * p) Y) : energy q0 p0 σ0 J (writes q0 p0 σ0 J w) = writes q0 p0 σ0 J (joint (q * p) (0 : Y →L[ℂ] Y) (rate q σ) w) := by
  rw [energy_at, LinearIsometryEquiv.symm_apply_apply]

/-- **The energy is self-adjoint.** -/
theorem energy_self (u v : Both (q * p) Y) : ⟪energy q0 p0 σ0 J u, v⟫_ℂ = ⟪u, energy q0 p0 σ0 J v⟫_ℂ := by
  have a := both_self (g := (0 : Y →L[ℂ] Y)) (fun u v => by simp) (q * p) (rate q σ) ((writes q0 p0 σ0 J).symm u) ((writes q0 p0 σ0 J).symm v)
  rw [← (writes q0 p0 σ0 J).inner_map_map, ← (writes q0 p0 σ0 J).inner_map_map ((writes q0 p0 σ0 J).symm u)] at a
  simpa only [energy_at, LinearIsometryEquiv.apply_symm_apply] using a

/-- The movement that belongs to this energy. -/
noncomputable def going (t : ℝ) (w : Both (q * p) Y) : Both (q * p) Y := writes q0 p0 σ0 J (jointly (q * p) (fun _ => ContinuousLinearMap.id ℂ Y) (rate q σ) t ((writes q0 p0 σ0 J).symm w))

omit [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] in
/-- The slope of a movement, seen at one state and through a fixed map. -/
theorem seen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : V →L[ℂ] V) {A : ℝ → V →L[ℂ] V} {A' : V →L[ℂ] V} {t : ℝ} (h : HasDerivAt A A' t) (x : V) : HasDerivAt (fun t => T (A t x)) (T (A' x)) t :=
  ((T ∘L ContinuousLinearMap.apply ℂ V x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- **It obeys Schrödinger's equation** with the energy `energy`, and it begins with the state `w`. -/
theorem going_moves (w : Both (q * p) Y) (t : ℝ) : going q0 p0 σ0 J 0 w = w ∧ HasDerivAt (fun t => going q0 p0 σ0 J t w) (-(Complex.I • energy q0 p0 σ0 J (going q0 p0 σ0 J t w))) t := by
  constructor
  · rw [going, jointly_zero rfl, ContinuousLinearMap.id_apply, LinearIsometryEquiv.apply_symm_apply]
  · have a := jointly_moves (d := q * p) (H := (0 : Y →L[ℂ] Y)) (U := fun _ => ContinuousLinearMap.id ℂ Y) (fun t => (hasDerivAt_const t _).congr_deriv (by simp)) (rate q σ) t
    have c := seen ((writes q0 p0 σ0 J).toContinuousLinearEquiv : Both (q * p) Y →L[ℂ] Both (q * p) Y) a ((writes q0 p0 σ0 J).symm w)
    refine c.congr_deriv ?_
    rw [going, energy_writes]
    show writes q0 p0 σ0 J (-(Complex.I • joint (q * p) (0 : Y →L[ℂ] Y) (rate q σ) _)) = _
    rw [map_neg, map_smul]
    rfl

/-- **What this energy does in one step.** The clock shows the mark `i σ` beside `y`. After the time `σ` it shows the mark `(i + 1) σ`, and the rest has gone from `J i` to `J (i + 1)`. -/
theorem one_step {i : ℤ} (h : 2 * |i| < q) (h' : 2 * |i + 1| < q) (y : Y) : going q0 p0 σ0 J σ (showing Y (q * p) (rate q σ) (i * σ) (J i y)) = showing Y (q * p) (rate q σ) ((i + 1 : ℤ) * σ) (J (i + 1) y) := by
  rw [← writes_showing q0 p0 σ0 J h, ← writes_showing q0 p0 σ0 J h', going, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  refine PiLp.ext fun k => ?_
  show OneTime.turn (-(rate q σ * (k : ℕ) * σ)) • OneTime.turn (-(rate q σ * (k : ℕ) * (i * σ))) • ((1 / √(q * p : ℕ) : ℝ) : ℂ) • y = OneTime.turn (-(rate q σ * (k : ℕ) * ((i + 1 : ℤ) * σ))) • ((1 / √(q * p : ℕ) : ℝ) : ℂ) • y
  rw [smul_smul, ← OneTime.turn_add]
  congr 2
  push_cast
  ring

end steps
end clock

#print axioms done_zero
#print axioms done_next
#print axioms act_hand
#print axioms act_showing
#print axioms step_mark
#print axioms writes_hand
#print axioms writes_showing
#print axioms writes_set
#print axioms energy_at
#print axioms energy_writes
#print axioms energy_self
#print axioms seen
#print axioms going_moves
#print axioms one_step
end Clockacts
