import Truelight
import Friedmann
import Onlywaves

/- **A closed universe with light and matter that act on each other.** In `Friedmann` the light was alone with the size of the universe. Here there is matter as well, of any kind and with any law of its own. It takes quanta out of the light and puts them back, with the strength of real light. Only one law holds for the whole. The energy between light and matter does not depend on time, and the state of the universe never changes. This state is a mixture of histories. In each of them the waves of the light go on, the matter obeys Schrödinger's equation with this moving light as a force, and the size of the universe obeys Friedmann's equation, up to a number that never changes. All of this happens in one time.

The size is treated as one more wave whose energy is negative: the level `m` of the size counts as `m` quanta with the energy `-2` each. -/
namespace Populated
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight
open Friedmann (link link_le)

section free
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : ℝ → V →L[ℂ] V}

/-- **What the interaction leaves alone goes on as without it.** `U₀` is a law and `U` is the same law with an additional energy `H`. The quantity `A` is turned evenly by `U₀`, and it commutes with `H`. Then its mean changes under the law `U` exactly as under the law `U₀`. -/
theorem untouched (hU : Evolves U₀ U H) {A : V →L[ℂ] V} {r : ℝ} (ticks : ∀ t x, A (U₀ t x) = turn (r * t) • U₀ t (A x)) (free : ∀ t, A * H t = H t * A) (v : V) (t : ℝ) : ⟪U t v, A (U t v)⟫_ℂ = turn (r * t) * ⟪v, A v⟫_ℂ := by
  set z : ℝ → V := fun t => (U₀ t).symm (U t v) with hz
  have back : ∀ t, U₀ t (z t) = U t v := fun t => LinearIsometryEquiv.apply_symm_apply _ _
  have d : ∀ t, HasDerivAt (fun t => ⟪z t, A (z t)⟫_ℂ) 0 t := fun t => by
    have m := hU.moves v t
    refine (m.inner ℂ ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t m)).congr_deriv ?_
    have e1 : A ((U₀ t).symm (H t (U t v))) = conj (turn (r * t)) • (U₀ t).symm (A (H t (U t v))) := paced_back ticks t _
    have e2 : A (z t) = conj (turn (r * t)) • (U₀ t).symm (A (U t v)) := paced_back ticks t _
    have f : A (H t (U t v)) = H t (A (U t v)) := by
      rw [← ContinuousLinearMap.mul_apply, free, ContinuousLinearMap.mul_apply]
    have s : ⟪H t (U t v), A (U t v)⟫_ℂ = ⟪U t v, H t (A (U t v))⟫_ℂ := by
      nth_rw 1 [← hU.sym t]
      rw [adjoint_inner_left]
    change ⟪z t, A (-Complex.I • (U₀ t).symm (H t (U t v)))⟫_ℂ + ⟪-Complex.I • (U₀ t).symm (H t (U t v)), A (z t)⟫_ℂ = 0
    rw [map_smul]
    rw [e1, e2, f, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, hz, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, s, map_neg, Complex.conj_I]
    ring
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  have z0 : z 0 = v := by rw [hz]; change (U₀ 0).symm (U 0 v) = v; rw [hU.start, LinearIsometryEquiv.symm_apply_apply]
  have c' : ⟪z t, A (z t)⟫_ℂ = ⟪v, A v⟫_ℂ := by simpa only [z0] using c
  rw [← c', ← back t, ticks, inner_smul_right, LinearIsometryEquiv.inner_map_map]

end free

section size
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- **The law of size and matter without light.** The level `m` of the size has the energy `-2 m`. The matter follows its own law `P`. A constant energy, such as the lowest energies of the size and of the light, can be counted as a part of `P`. -/
noncomputable abbrev sizes (P : ℝ → Q ≃ₗᵢ[ℂ] Q) : ℝ → Field Unit Q ≃ₗᵢ[ℂ] Field Unit Q := law (fun _ => -2) P

/-- The weight of the step from the level `m` to the next one, as a share of `C + 2`. -/
noncomputable def rise (C : ℕ) (n : Unit →₀ ℕ) : ℝ := if n () < C then link (n ()) / (C + 2) else 0

theorem rise_le (C : ℕ) (n : Unit →₀ ℕ) : |rise C n| ≤ 1 := by
  rw [rise]
  split_ifs with h
  · have a := link_le (n ())
    have b : ((n () : ℕ) : ℝ) ≤ C := by exact_mod_cast h.le
    have c : 0 ≤ link (n ()) := by rw [link]; positivity
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  · simp

/-- The energy of the level `m`, as a share of the largest one that is used. -/
noncomputable def hold (C : ℕ) (n : Unit →₀ ℕ) : ℝ := if n () ≤ C then (2 * n () + 3 / 2) / (2 * C + 3 / 2) else 0

theorem hold_le (C : ℕ) (n : Unit →₀ ℕ) : |hold C n| ≤ 1 := by
  rw [hold]
  split_ifs with h
  · have b : ((n () : ℕ) : ℝ) ≤ C := by exact_mod_cast h
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  · simp

variable [CompleteSpace Q]

/-- The part of the squared size that goes one level up. Levels above `C` are left out. -/
noncomputable def grow (C : ℕ) : Field Unit Q →L[ℂ] Field Unit Q := ((C + 2 : ℝ) : ℂ) • (adjoint (hand (W := Q) ()) * shade (rise C) (rise_le C))

/-- The part of the squared size that stays in each level. It is the energy of the size with the other sign. -/
noncomputable def stay (C : ℕ) : Field Unit Q →L[ℂ] Field Unit Q := ((2 * C + 3 / 2 : ℝ) : ℂ) • shade (hold C) (hold_le C)

/-- **The square of the size**, for the levels up to `C`. -/
noncomputable def square (C : ℕ) : Field Unit Q →L[ℂ] Field Unit Q := stay C + (grow C + adjoint (grow (Q := Q) C))

/-- **The matrix of the squared size** is the one of `Friedmann`: from the level `m` it leads to the level `m + 1` with the number `link m`. -/
theorem grow_only {C m : ℕ} (hm : m < C) (q : Q) : grow C (only (Finsupp.single () m) q) = only (Finsupp.single () (m + 1)) ((link m : ℂ) • q) := by
  have e : (Finsupp.single () m : Unit →₀ ℕ) () = m := Finsupp.single_eq_same
  have c : (C + 2 : ℝ) ≠ 0 := by positivity
  rw [grow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, shade, weigh_only, hand_take, put_only, Friedmann.only_smul, Friedmann.only_smul, smul_smul, ← Finsupp.single_add, rise, e, if_pos hm, ← Complex.ofReal_mul, mul_div_cancel₀ _ c]

omit [CompleteSpace Q] in
/-- In the level `m` the squared size has the mean `2 m + 3 / 2`. -/
theorem stay_only {C m : ℕ} (hm : m ≤ C) (q : Q) : stay C (only (Finsupp.single () m) q) = only (Finsupp.single () m) (((2 * m + 3 / 2 : ℝ) : ℂ) • q) := by
  have e : (Finsupp.single () m : Unit →₀ ℕ) () = m := Finsupp.single_eq_same
  have c : (2 * C + 3 / 2 : ℝ) ≠ 0 := by positivity
  rw [stay, ContinuousLinearMap.smul_apply, shade, weigh_only, Friedmann.only_smul, Friedmann.only_smul, smul_smul, hold, e, if_pos hm, ← Complex.ofReal_mul, mul_div_cancel₀ _ c]

/-- The law of the size turns the step to the next level evenly, with the frequency `2`. -/
theorem grow_ticks (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (C : ℕ) (t : ℝ) (x : Field Unit Q) : grow C (sizes P t x) = turn (-2 * t) • sizes P t (grow C x) := by
  have up : ∀ y : Field Unit Q, adjoint (hand (W := Q) ()) (sizes P t y) = turn (-2 * t) • sizes P t (adjoint (hand ()) y) := fun y => by
    refine ext_inner_left ℂ fun w => ?_
    obtain ⟨z, rfl⟩ := (sizes P t).surjective w
    rw [adjoint_inner_right, Onlywaves.hand_ticks, inner_smul_left, LinearIsometryEquiv.inner_map_map, inner_smul_right, LinearIsometryEquiv.inner_map_map, adjoint_inner_right, turn_conj]
    congr 2
    ring
  rw [grow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, shade, weigh_law, up, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_smul, smul_comm]

omit [CompleteSpace Q] in
theorem stay_ticks (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (C : ℕ) (t : ℝ) (x : Field Unit Q) : stay C (sizes P t x) = turn (0 * t) • sizes P t (stay C x) := by
  rw [stay, ContinuousLinearMap.smul_apply, shade, weigh_law, ContinuousLinearMap.smul_apply, map_smul, zero_mul, show turn 0 = 1 by simp [turn], one_smul]

/-- The size does not notice what is done to the matter. -/
theorem grow_free (C : ℕ) (g : Q →L[ℂ] Q) : grow C * beside (κ := Unit) g = beside g * grow C := by
  have a : ∀ y : Field Unit Q, adjoint (hand (W := Q) ()) (beside g y) = beside g (adjoint (hand ()) y) := fun y => by
    rw [hand_take]
    exact (congrArg (fun A : Field Unit Q →L[ℂ] Field Unit Q => A y) (beside_put g (Finsupp.single () 1)).eq).symm
  refine ContinuousLinearMap.ext fun x => ?_
  have b : shade (rise C) (rise_le C) (beside g x) = beside g (shade (rise C) (rise_le C) x) := same fun n => by
    rw [shade_at, beside_at, beside_at, shade_at, map_smul]
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, grow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, b, a, map_smul]

omit [CompleteSpace Q] in
theorem stay_free (C : ℕ) (g : Q →L[ℂ] Q) : stay C * beside (κ := Unit) g = beside g * stay C := by
  refine ContinuousLinearMap.ext fun x => ?_
  have b : shade (hold C) (hold_le C) (beside g x) = beside g (shade (hold C) (hold_le C) x) := same fun n => by
    rw [shade_at, beside_at, beside_at, shade_at, map_smul]
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, stay, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, b, map_smul]

end size

section whole
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [Countable κ] in
theorem beside_mul (A B : W →L[ℂ] W) : beside (κ := κ) (A * B) = beside A * beside B := ContinuousLinearMap.ext fun x => same fun n => by
  rw [beside_at, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, beside_at, beside_at]

/-- What the law of the rest turns evenly is turned evenly with the light beside it. -/
theorem beside_ticks {A : W →L[ℂ] W} {r : ℝ} (h : ∀ t x, A (R t x) = turn (r * t) • R t (A x)) (t : ℝ) (x : Field κ W) : beside A (law f R t x) = turn (r * t) • law f R t (beside A x) := same fun n => by
  rw [beside_at, law_at, at_smul, law_at, beside_at, map_smul, h, smul_comm]

variable [CompleteSpace W]

/-- If a quantity commutes with what the matter does, it commutes with the energy with which matter and light act on each other. -/
theorem glow_free {A : W →L[ℂ] W} {g : κ → W →L[ℂ] W} (h : ∀ k, A * g k = g k * A) (h' : ∀ k, A * adjoint (g k) = adjoint (g k) * A) (N : κ → ℕ) (s : Finset κ) : beside A * glow g N s = glow g N s * beside A := by
  have st : ∀ (B : W →L[ℂ] W) k, beside (κ := κ) B * strong k (N k) = strong k (N k) * beside B := fun B k => by
    rw [strong, ← mul_assoc, show beside (κ := κ) B * hand k = hand k * beside B from (beside_swap B 0 (Finsupp.single k 1)).eq, mul_assoc, dim, ← weigh_beside, mul_assoc]
  have one : ∀ (B : W →L[ℂ] W), (∀ k, B * g k = g k * B) → ∀ k, beside (κ := κ) B * (beside (g k) * strong k (N k)) = beside (g k) * strong k (N k) * beside B := fun B hB k => by
    rw [← mul_assoc, ← beside_mul, hB, beside_mul, mul_assoc, st, mul_assoc]
  have h'' : ∀ k, adjoint A * g k = g k * adjoint A := fun k => by
    have := congrArg adjoint (h' k)
    rw [reverse, reverse, adjoint_adjoint] at this
    exact this.symm
  have two : ∀ k, beside (κ := κ) A * adjoint (beside (g k) * strong k (N k)) = adjoint (beside (g k) * strong k (N k)) * beside A := fun k => by
    have := congrArg adjoint (one (adjoint A) h'' k)
    rw [reverse (beside (adjoint A)) (beside (g k) * strong k (N k)), reverse (beside (g k) * strong k (N k)) (beside (adjoint A)), beside_star, adjoint_adjoint] at this
    exact this.symm
  rw [glow, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_add, add_mul, one A h, two]

end whole

section any
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A D : W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ}

/-- What a quantity `B` of the rest of the universe shows on average in the state `v`. -/
noncomputable def shown (B : W →L[ℂ] W) (v : Field κ W) : ℝ := (⟪v, beside (κ := κ) B v⟫_ℂ).re

/-- **Friedmann's equation for a closed universe with light.** `S t` is the square of the size at the time `t`, and `E` is the energy that stands against the size. For a classical universe Friedmann's equation says `S' ^ 2 = 4 S (2 E - S)`. Then the size swings between zero and its largest value. The number `q` says how much is missing from this. The second derivative of `S` is `4 (E - S)` for every `q`. -/
def Breathes (S : ℝ → ℝ) (E q : ℝ) : Prop := ∃ S' : ℝ → ℝ, (∀ t, HasDerivAt S (S' t) t) ∧ (∀ t, HasDerivAt S' (4 * (E - S t)) t) ∧ ∀ t, S' t ^ 2 = 4 * S t * (2 * E - S t) - 4 * q

/-- How far the mean of `A + A†` can swing if the law only turns `A`. -/
noncomputable def reach (A : W →L[ℂ] W) (v : Field κ W) : ℝ := 2 * ‖⟪v, beside (κ := κ) A v⟫_ℂ‖

omit [Countable κ] in
theorem shown_parts (A D : W →L[ℂ] W) (v : Field κ W) : shown (D + (A + adjoint A)) v = shown D v + 2 * (⟪v, beside (κ := κ) A v⟫_ℂ).re := by
  have a : beside (κ := κ) (adjoint A) = adjoint (beside A) := (beside_star _).symm
  rw [shown, shown, beside_add, beside_add, a, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, adjoint_inner_right, ← inner_conj_symm (beside (κ := κ) A v) v, Complex.add_conj, Complex.add_re, Complex.ofReal_re]

/-- **A quantity that swings.** `D` is left alone by the law of the rest and `A` is turned with the frequency `2`. The matter does not touch them. Then `D + A + A†` swings with the period `π` in every state, also while matter and light act on each other. -/
structure Swinging (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (A D : W →L[ℂ] W) : Prop where
  turns : ∀ t x, A (R t x) = turn (-2 * t) • R t (A x)
  stays : ∀ t x, D (R t x) = turn (0 * t) • R t (D x)
  free : ∀ k, A * g k = g k * A
  free' : ∀ k, A * adjoint (g k) = adjoint (g k) * A
  still : ∀ k, D * g k = g k * D
  still' : ∀ k, D * adjoint (g k) = adjoint (g k) * D

variable {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W}

theorem Swinging.follows (h : Swinging R g A D) (hU : Evolves (law f R) U fun _ => glow g N s) (v : Field κ W) (t : ℝ) : shown (D + (A + adjoint A)) (U t v) = shown D v + 2 * (turn (-2 * t) * ⟪v, beside (κ := κ) A v⟫_ℂ).re := by
  have a := untouched hU (beside_ticks h.stays) (fun _ => glow_free h.still h.still' N s) v t
  have b := untouched hU (beside_ticks h.turns) (fun _ => glow_free h.free h.free' N s) v t
  rw [zero_mul, show turn 0 = 1 by simp [turn], one_mul] at a
  rw [shown_parts, shown, a, b, shown]

/-- The law changes neither the part that does not swing nor the reach of the other part. -/
theorem Swinging.kept (h : Swinging R g A D) (hU : Evolves (law f R) U fun _ => glow g N s) (v : Field κ W) (t : ℝ) : shown D (U t v) = shown D v ∧ reach A (U t v) = reach A v := by
  have a := untouched hU (beside_ticks h.stays) (fun _ => glow_free h.still h.still' N s) v t
  have b := untouched hU (beside_ticks h.turns) (fun _ => glow_free h.free h.free' N s) v t
  rw [zero_mul, show turn 0 = 1 by simp [turn], one_mul] at a
  exact ⟨by rw [shown, a, shown], by rw [reach, b, norm_mul, turn_norm, one_mul, reach]⟩

/-- **Friedmann's equation, up to a number.** For the mean of a quantity that swings, the number that is missing is `E ^ 2` minus the square of its reach. So the equation is exact if the quantity swings as far as it can, between zero and `2 E`. -/
theorem Swinging.first (h : Swinging R g A D) (hU : Evolves (law f R) U fun _ => glow g N s) (v : Field κ W) : Breathes (fun t => shown (D + (A + adjoint A)) (U t v)) (shown D v) (shown D v ^ 2 - reach A v ^ 2) := by
  set d := ⟪v, beside (κ := κ) A v⟫_ℂ with hd
  have e : ∀ t, shown (D + (A + adjoint A)) (U t v) = shown D v + 2 * (d.re * Real.cos (2 * t) + d.im * Real.sin (2 * t)) := fun t => by
    rw [h.follows hU, ← hd, Complex.mul_re]
    have c : (turn (-2 * t)).re = Real.cos (2 * t) := by rw [turn]; simp [Complex.exp_re]
    have s : (turn (-2 * t)).im = -Real.sin (2 * t) := by rw [turn]; simp [Complex.exp_im]
    rw [c, s]
    ring
  have two : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * t) 2 t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  refine ⟨fun t => 4 * (d.im * Real.cos (2 * t) - d.re * Real.sin (2 * t)), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [funext e]
    exact (((((two t).cos.const_mul d.re).add ((two t).sin.const_mul d.im)).const_mul 2).const_add _).congr_deriv (by ring)
  · beta_reduce
    rw [e]
    exact ((((two t).cos.const_mul d.im).sub ((two t).sin.const_mul d.re)).const_mul 4).congr_deriv (by ring)
  · have n : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    beta_reduce
    rw [e, reach, ← hd]
    linear_combination (16 * (d.re ^ 2 + d.im ^ 2)) * Real.sin_sq_add_cos_sq (2 * t) - 16 * n

/-- **The same as an equation of motion.** -/
theorem Swinging.moves (h : Swinging R g A D) (hU : Evolves (law f R) U fun _ => glow g N s) (v : Field κ W) :
    ∃ S' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => shown (D + (A + adjoint A)) (U t v)) (S' t) t) ∧ ∀ t, HasDerivAt S' (4 * (shown D v - shown (D + (A + adjoint A)) (U t v))) t :=
  (h.first hU v).imp fun _ x => ⟨x.1, x.2.1⟩

/-- **A mixture of histories in moving light.** The histories are `χ j`, finitely many. They are moved by the law `U` of light and matter together, where `R` is the law of everything except the light, and `g k` is what the matter does when it takes a quantum out of the wave `k`.

* `phases`, `strengths`, `chances`: in the history `j` the wave `k` has the phase `w j k` and the amplitude `ρ j k`, and the chances of the histories add up to one.
* `goes`: at each time `t` up to `T` the wave `k` has gone on at its frequency `f k`, up to `ε` in the mean square over the histories.
* `keeps`: the amplitudes stay as they are, up to `ε`.
* `shows`: for everything except the light, the mixture shows what the state `Φ` shows, up to `ε`.
* `obeys`: everything except the light obeys Schrödinger's equation with the force of this classical wave (the law `m j`), up to `t ε`. -/
structure Moving (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) : Prop where
  phases : ∀ j k, ‖w j k‖ = 1
  strengths : ∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  goes : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  keeps : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  shows : ∀ t, 0 ≤ t → t ≤ T → ∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ ε * ‖B‖
  obeys : ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2

/-- **Every state that never changes is such a mixture**, if the waves are measured in units of enough quanta. This is `Truelight.true_limit`. -/
theorem moving [DecidableEq κ] {T G ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W),
    (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U g N s Φ T ε χ w ρ := by
  obtain ⟨N₀, all⟩ := true_limit (κ := κ) (W := W) T0 G0 e0
  refine ⟨N₀, fun f R U g N s Φ hU one rest big hG => ?_⟩
  obtain ⟨J, i, χ, w, ρ, w1, ρ1, sum, h⟩ := all f R U g N s Φ hU one rest big hG
  exact ⟨J, i, χ, w, ρ, w1, ρ1, sum, fun t t0 tT => (h t t0 tT).1, fun t t0 tT => (h t t0 tT).2.1, fun t t0 tT => (h t t0 tT).2.2.1, fun t t0 tT => (h t t0 tT).2.2.2⟩

/-- The force of the wave in a history is never larger than the one at the greatest amplitude. -/
theorem Moving.force_le {Φ : Field κ W} {T ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} (h : Moving f R U g N s Φ T ε χ w ρ) (j : J) (k : κ) : ‖(ρ j k : ℂ) * w j k‖ ≤ 1 := by
  rw [norm_mul, h.phases, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.strengths j k).1]
  exact (h.strengths j k).2

end any

section world
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {g : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ}

/-- What the matter does, with the size beside it. -/
noncomputable def does (g : κ → Q →L[ℂ] Q) (k : κ) : Field Unit Q →L[ℂ] Field Unit Q := beside (g k)

omit [Countable κ] in
/-- The size of the universe swings in this sense, whatever the matter is and does. -/
theorem swinging (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : κ → Q →L[ℂ] Q) (C : ℕ) : Swinging (sizes P) (does g) (grow C) (stay C) where
  turns := grow_ticks P C
  stays := stay_ticks P C
  free k := grow_free C (g k)
  free' k := by rw [does, beside_star]; exact grow_free C _
  still k := stay_free C (g k)
  still' k := by rw [does, beside_star]; exact stay_free C _

/-- **The size of the universe while light and matter act on each other.** At the time `t` the mean of the squared size is a constant number and a swing with the period `π`. This holds in every state. -/
theorem follows (hU : Evolves (law f (sizes P)) U fun _ => glow (does g) N s) (C : ℕ) (v : Field κ (Field Unit Q)) (t : ℝ) :
    shown (square C) (U t v) = shown (stay C) v + 2 * (turn (-2 * t) * ⟪v, beside (κ := κ) (grow (Q := Q) C) v⟫_ℂ).re :=
  (swinging P g C).follows hU v t

/-- **An equation of motion for the size, with matter that acts on the light.** Let `S t` be the mean of the squared size at the time `t`. Its second derivative is `4 (E - S)`. Here `E` is the energy that stands against the size. If the state obeys the constraint, this is the energy of light and matter with everything they do to each other, up to a constant number. The equation holds exactly and in every state. It follows from Friedmann's equation, but it says less: a size that stands still at `E` obeys it as well. Friedmann's equation itself is in `friedmann`. -/
theorem moves (hU : Evolves (law f (sizes P)) U fun _ => glow (does g) N s) (C : ℕ) (v : Field κ (Field Unit Q)) :
    ∃ S' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => shown (square C) (U t v)) (S' t) t) ∧ ∀ t, HasDerivAt S' (4 * (shown (stay C) v - shown (square C) (U t v))) t :=
  (swinging P g C).moves hU v

/-- The energy that stands against the size and the reach of the size never change. -/
theorem kept (hU : Evolves (law f (sizes P)) U fun _ => glow (does g) N s) (C : ℕ) (v : Field κ (Field Unit Q)) (t : ℝ) : shown (stay C) (U t v) = shown (stay C) v ∧ reach (grow C) (U t v) = reach (grow C) v := (swinging P g C).kept hU v t

/-- **Friedmann's equation in every state, up to a number that never changes.** `Breathes` is Friedmann's equation for a closed universe with light. For the mean of the squared size it holds in every state, with the energy `E` that stands against the size. What is missing is `E ^ 2` minus the square of the largest swing in this state. It is zero exactly if the size swings between zero and `2 E`. -/
theorem friedmann (hU : Evolves (law f (sizes P)) U fun _ => glow (does g) N s) (C : ℕ) (v : Field κ (Field Unit Q)) : Breathes (fun t => shown (square C) (U t v)) (shown (stay C) v) (shown (stay C) v ^ 2 - reach (grow C) v ^ 2) :=
  (swinging P g C).first hU v

omit [Countable κ] in
theorem does_drive (g : κ → Q →L[ℂ] Q) (ω : κ → ℝ) (s : Finset κ) (a : κ → ℂ) (t : ℝ) : beside (κ := Unit) (drive g ω s a t) = drive (does g) ω s a t := by
  rw [drive, drive, beside_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [beside_add, ← beside_star, beside_smul, does]

omit [Countable κ] in
/-- The law of the matter in a classical wave, with the size beside it. -/
theorem beside_size {m : ℝ → Q ≃ₗᵢ[ℂ] Q} {ω : κ → ℝ} {a : κ → ℂ} (a1 : ∀ k, ‖a k‖ ≤ 1) (h : Evolves P m (drive g ω s a)) : Evolves (sizes P) (sizes m) (drive (does g) ω s a) := by
  have E := carry (κ := Unit) (f := fun _ => -2) h (fun t => drive_le g ω s a1 t) fun t => by rw [beside_star, drive_sym]
  rwa [show (fun t => beside (κ := Unit) (drive g ω s a t)) = drive (does g) ω s a from funext fun t => does_drive g ω s a t] at E

/-- **In such a mixture the matter alone obeys Schrödinger's equation, and the size goes on beside it.** -/
theorem matter_obeys {Φ : Field κ (Field Unit Q)} {T ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ (Field Unit Q)} {w : J → κ → ℂ} {ρ : J → κ → ℝ} (h : Moving f (sizes P) U (does g) N s Φ T ε χ w ρ) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T)
    {m : J → ℝ → Q ≃ₗᵢ[ℂ] Q} (hm : ∀ j, Evolves P (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) : ∑ j, ‖U t (χ j) - law f (sizes (m j)) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2 :=
  h.obeys t t0 tT (fun j => sizes (m j)) fun j => beside_size (h.force_le j) (hm j)

/-- **One time for light, matter and the size of the universe.** Space is closed. The universe contains light with any number of waves, matter of any kind, and it has a size. Matter and light act on each other with the strength of real light. The energy between them does not depend on time. If the law `P` of the matter alone does the same at every time, so does the law `U` of the whole (`Alltogether.law_exists`). The state `Φ` of the universe obeys the constraint: the law does nothing to it, so it never changes.

Fix a time `T`, a strength `G` of the interaction and an error `ε`. Then there is a number `N₀` such that the following holds, if the waves are measured in units of at least `N₀` quanta (`N k ≥ N₀`, and the cap at `N k`). The state `Φ` is a mixture of finitely many histories `χ j`, and the time `t` is the same in all three statements:

* The waves of the light go on, each at its own frequency (`Moving`).
* The matter obeys Schrödinger's equation with the force of this moving light, up to `t ε` in the mean square over the histories.
* The mean `S` of the squared size obeys `S'' = 4 (E - S)` in each history, exactly. This is the equation of motion that follows from Friedmann's equation. How far the size swings depends on the state (`friedmann`). -/
theorem one_time [DecidableEq κ] {T G ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ (f : κ → ℝ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (g : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ (Field Unit Q)),
    (Evolves (law f (sizes P)) U fun _ => glow (does g) N s) → ‖Φ‖ = 1 → (∀ t, U t Φ = Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f (sizes P) U (does g) N s Φ T ε χ w ρ ∧
      (∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → Q ≃ₗᵢ[ℂ] Q, (∀ j, Evolves P (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (sizes (m j)) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2) ∧
      ∀ (C : ℕ) j, ∃ S' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => shown (square C) (U t (χ j))) (S' t) t) ∧ ∀ t, HasDerivAt S' (4 * (shown (stay C) (χ j) - shown (square C) (U t (χ j)))) t := by
  refine (moving (κ := κ) (W := Field Unit Q) T0 G0 e0).imp fun N₀ all f P U g N s Φ hU one rest big hG => ?_
  obtain ⟨J, i, χ, w, ρ, h⟩ := all f (sizes P) U (does g) N s Φ hU one (fun t => ⟨1, by rw [one_smul]; exact rest t⟩) big ((Finset.sum_le_sum fun k _ => beside_norm (κ := Unit) (g k)).trans hG)
  exact ⟨J, i, χ, w, ρ, h, fun t t0 tT m hm => matter_obeys h t0 tT hm, fun C j => moves hU C (χ j)⟩

end world

#print axioms untouched
#print axioms rise_le
#print axioms hold_le
#print axioms grow_only
#print axioms stay_only
#print axioms grow_ticks
#print axioms stay_ticks
#print axioms grow_free
#print axioms stay_free
#print axioms beside_mul
#print axioms beside_ticks
#print axioms glow_free
#print axioms shown_parts
#print axioms Swinging.follows
#print axioms Swinging.kept
#print axioms Swinging.first
#print axioms Swinging.moves
#print axioms moving
#print axioms Moving.force_le
#print axioms swinging
#print axioms follows
#print axioms moves
#print axioms kept
#print axioms friedmann
#print axioms does_drive
#print axioms beside_size
#print axioms matter_obeys
#print axioms one_time
end Populated
