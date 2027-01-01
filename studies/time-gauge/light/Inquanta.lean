import Backforth
import Movedatom

/- **An atom in one wave, with the full interaction.** The atom has two levels. It acts on one wave `k` of a field through `flip a`, which takes the atom up or down, times the sum of the lowering operator of the wave and its reverse. Nothing is left out of the interaction and no frequency is chosen. Here a state of atom and field that never changes is written in numbers of quanta. It has one energy (`sharp_energy`). Its numbers obey two equations that connect each number of quanta with the next and the one before (`balance`, `ladder`). And the connection of the level of the atom with a power of the hand of the wave is a sum over these numbers (`tie`). -/
namespace Inquanta
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_norm turn_add)
open Inlight (Evolves)
open Stored (Store only only_inner only_at same at_add at_smul chance chance_all)
open Waveclocks (Field energy energy_add energy_one hand hand_at take beside beside_at law)
open Truecounts (root root_nonneg root_le_one dim dim_at dim_small hand_small put_at norm_le_at size_at at_sub)
open Truelight (glow)
open Lawstands (Two level climb climb_at climb_back beats beats_level glow_one)
open Movedatom (upper)

section turns

/-- **A number of length one that goes on evenly.** It depends continuously on the time, and it is multiplied when times are added. Then it turns at a fixed rate. -/
theorem even_turn {p : ℝ → ℂ} (cont : Continuous p) (mul : ∀ s t, p (s + t) = p s * p t) (one : ∀ t, ‖p t‖ = 1) : ∃ E : ℝ, ∀ t, p t = turn (-E * t) := by
  have ne : ∀ t, p t ≠ 0 := fun t => norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero)
  have p0 : p 0 = 1 := by
    have h := mul 0 0
    rw [add_zero] at h
    exact (mul_left_cancel₀ (ne 0) (by rw [mul_one]; exact h)).symm
  -- a short stretch of time over which the integral is not zero
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, ∀ x : ℝ, |x| < δ → ‖p x - 1‖ < 1 / 2 := by
    obtain ⟨δ, d0, h⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) (1 / 2) (by norm_num)
    refine ⟨δ, d0, fun x hx => ?_⟩
    have := h (show dist x 0 < δ by rwa [Real.dist_eq, sub_zero])
    rwa [p0, dist_eq_norm] at this
  set h : ℝ := δ / 2 with hh
  have h0 : 0 < h := by positivity
  set c : ℂ := ∫ x in (0 : ℝ)..h, p x with hc
  have c0 : c ≠ 0 := fun z => by
    have e : ∫ x in (0 : ℝ)..h, (p x - 1) = c - (h : ℂ) := by
      rw [intervalIntegral.integral_sub (cont.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
      simp [hc]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := 1 / 2) (f := fun x => p x - 1) fun x hx => by
      rw [Set.uIoc_of_le h0.le] at hx
      exact (hδ x (by rw [abs_of_pos hx.1]; linarith [hx.2])).le
    rw [e, z, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le, sub_zero, abs_of_pos h0] at b
    linarith
  have shift : ∀ t, p t * c = ∫ x in t..t + h, p x := fun t => by
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := h) p t
    rw [add_zero] at e
    rw [← e, hc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => (mul t x).symm
  set l : ℂ := (p h - 1) / c with hl
  have der : ∀ t, HasDerivAt p (p t * l) t := fun t => by
    have F := fun b => (cont.integral_hasStrictDerivAt 0 b).hasDerivAt
    have e : p = fun t => ((∫ x in (0 : ℝ)..(t + h), p x) - ∫ x in (0 : ℝ)..t, p x) / c := funext fun t => by
      rw [intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _), ← shift, mul_div_cancel_right₀ _ c0]
    have d : HasDerivAt (fun t => ((∫ x in (0 : ℝ)..(t + h), p x) - ∫ x in (0 : ℝ)..t, p x) / c) ((p (t + h) - p t) / c) t := (((F (t + h)).comp_add_const t h).sub (F t)).div_const c
    rw [← e] at d
    refine d.congr_deriv ?_
    rw [mul, hl]
    ring
  have q : ∀ t : ℝ, p t * Complex.exp (-(l * t)) = 1 := fun t => by
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p t * Complex.exp (-(l * t))) 0 t := fun t => by
      have e1 : HasDerivAt (fun t : ℝ => Complex.exp (-(l * (t : ℂ)))) (Complex.exp (-(l * t)) * -(l * 1)) t :=
        (((hasDerivAt_id (t : ℂ)).const_mul l).neg.cexp).comp_ofReal
      refine ((der t).mul e1).congr_deriv ?_
      ring
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    simpa [p0] using this
  have pe : ∀ t : ℝ, p t = Complex.exp (l * t) := fun t => by
    have e : Complex.exp (-(l * t)) * Complex.exp (l * t) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc p t = p t * (Complex.exp (-(l * t)) * Complex.exp (l * t)) := by rw [e, mul_one]
      _ = Complex.exp (l * t) := by rw [← mul_assoc, q, one_mul]
  have re : l.re = 0 := by
    have n := one 1
    rw [pe, Complex.norm_exp] at n
    simpa using n
  refine ⟨-l.im, fun t => ?_⟩
  rw [pe, turn]
  congr 1
  apply Complex.ext <;> simp [re]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **A state that never changes has one energy.** The law does the same at every time and is continuous in time on the state `Φ`, and it only multiplies `Φ` by a number. Then this number turns at a fixed rate `E`. -/
theorem sharp_turn {U : ℝ → V ≃ₗᵢ[ℂ] V} {Φ : V} (group : ∀ s t x, U (s + t) x = U s (U t x)) (cont : Continuous fun t => U t Φ) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) : ∃ E : ℝ, ∀ t, U t Φ = turn (-E * t) • Φ := by
  choose p hp using rest
  have ne : Φ ≠ 0 := norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero)
  have pe : p = fun t => ⟪Φ, U t Φ⟫_ℂ := funext fun t => by
    rw [hp, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
    simp
  have pc : Continuous p := by rw [pe]; exact continuous_const.inner cont
  have pm : ∀ s t, p (s + t) = p s * p t := fun s t => by
    have h := group s t Φ
    rw [hp, hp t, map_smul, hp s, smul_smul] at h
    rw [smul_left_injective ℂ ne h, mul_comm]
  have p1 : ∀ t, ‖p t‖ = 1 := fun t => by
    have := congrArg norm (hp t)
    rwa [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one, eq_comm] at this
  obtain ⟨E, hE⟩ := even_turn pc pm p1
  exact ⟨E, fun t => by rw [hp, hE]⟩

variable [CompleteSpace V]

/-- **The equation of a state with one energy, seen from a state that the free law only turns.** The free law `U₀` turns `x` with the energy `e`. The full law has the additional energy `H` and turns `Φ` with the energy `E`. Then `(E - e) ⟪x, Φ⟫ = ⟪x, H Φ⟫`. The energy behind `U₀` need not be bounded. -/
theorem weighs {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : V →L[ℂ] V} (hU : Evolves U₀ U fun _ => H) {x Φ : V} {e E : ℝ} (free : ∀ t, U₀ t x = turn (-e * t) • x) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) : ((E - e : ℝ) : ℂ) * ⟪x, Φ⟫_ℂ = ⟪x, H Φ⟫_ℂ := by
  have t0 : turn 0 = 1 := by simp [turn]
  have U0 : U 0 Φ = Φ := by rw [rest, mul_zero, t0, one_smul]
  have x0 : U₀ 0 x = x := by rw [free, mul_zero, t0, one_smul]
  have d1 : HasDerivAt (fun t => ⟪x, (U₀ t).symm (U t Φ)⟫_ℂ) ⟪x, -Complex.I • (U₀ 0).symm (H (U 0 Φ))⟫_ℂ 0 :=
    ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hU.moves Φ 0)
  have e1 : (fun t => ⟪x, (U₀ t).symm (U t Φ)⟫_ℂ) = fun t => turn ((e - E) * t) * ⟪x, Φ⟫_ℂ := funext fun t => by
    rw [← LinearIsometryEquiv.inner_map_map (U₀ t), LinearIsometryEquiv.apply_symm_apply, free, rest, inner_smul_left, inner_smul_right, Anyroom.turn_conj, ← mul_assoc, ← turn_add]
    congr 2
    ring
  have d2 : HasDerivAt (fun t => turn ((e - E) * t) * ⟪x, Φ⟫_ℂ) (Complex.I * ((e - E : ℝ) : ℂ) * turn ((e - E) * 0) * ⟪x, Φ⟫_ℂ) 0 := (Anyroom.turn_moves (e - E) 0).mul_const _
  rw [e1] at d1
  have u := d1.unique d2
  rw [U0, inner_smul_right, ← LinearIsometryEquiv.inner_map_map (U₀ 0), LinearIsometryEquiv.apply_symm_apply, x0, mul_zero, t0, mul_one] at u
  have i : Complex.I * (((E - e : ℝ) : ℂ) * ⟪x, Φ⟫_ℂ - ⟪x, H Φ⟫_ℂ) = 0 := by
    push_cast at u ⊢
    linear_combination u
  exact sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_left Complex.I_ne_zero)

/-- The connection with the reverse of a hand is the mirror image of the connection with the hand, for a quantity that can be measured and that the hand leaves alone. -/
theorem back_inner (b P : V →L[ℂ] V) (com : P * b = b * P) (sym : adjoint P = P) (x : V) : ⟪x, adjoint b (P x)⟫_ℂ = conj ⟪x, b (P x)⟫_ℂ := by
  have e : ⟪P x, b x⟫_ℂ = ⟪x, b (P x)⟫_ℂ := by
    nth_rw 1 [← sym]
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, com, ContinuousLinearMap.mul_apply]
  rw [adjoint_inner_right, ← inner_conj_symm, e]

end turns

section atom

/-- **The full step of the atom.** It takes the atom up if it is down, and down if it is up, with the strength `a`. -/
noncomputable def flip (a : ℝ) : Two →L[ℂ] Two := climb a + adjoint (climb a)

theorem level_at (b c : Bool) : level b c = if c = b then 1 else 0 := by rw [level, only_at]

/-- The amplitude of a level. -/
theorem level_in (b : Bool) (v : Two) : ⟪level b, v⟫_ℂ = v b := by
  rw [level, only_inner]
  simp

theorem in_level (b : Bool) (v : Two) : ⟪v, level b⟫_ℂ = conj (v b) := by rw [← inner_conj_symm, level_in]

/-- What the full step does to the two amplitudes: it exchanges them and multiplies by `a`. -/
theorem flip_at (a : ℝ) (v : Two) (b : Bool) : flip a v b = (a : ℂ) * v (!b) := by
  rw [flip, ContinuousLinearMap.add_apply, at_add, climb_at, climb_back, at_smul, at_smul, at_smul, at_smul, level_at, level_at, level_in, level_in]
  cases b <;> simp [mul_comm]

/-- The full step can be measured. -/
theorem flip_sym (a : ℝ) : adjoint (flip a) = flip a := by rw [flip, map_add, adjoint_adjoint, add_comm]

theorem upper_at (v : Two) (b : Bool) : upper v b = if b then v true else 0 := by
  rw [upper, Friedmann.step_at, at_smul, level_at, level_in]
  cases b <;> simp

/-- The question whether the atom is up can be asked. -/
theorem upper_sym : adjoint upper = upper := Oneatom.step_star _ _

theorem upper_small : ‖upper‖ ≤ 1 := Oneatom.step_small true true

/-- The squared length of a state of the atom is the sum over the two levels. -/
theorem two_norm (v : Two) : ‖v‖ ^ 2 = ‖v true‖ ^ 2 + ‖v false‖ ^ 2 := by
  rw [← chance_all, chance, Measure.restrict_univ, integral_fintype _ (Integrable.of_finite), Fintype.sum_bool]
  simp

/-- The full step multiplies every length by `|a|`. -/
theorem flip_norm (a : ℝ) (v : Two) : ‖flip a v‖ = |a| * ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, two_norm, two_norm v, flip_at, flip_at, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Bool.not_true, Bool.not_false]
  ring

theorem flip_small (a : ℝ) : ‖flip a‖ ≤ |a| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun v => (flip_norm a v).le

end atom

section field
variable {κ : Type*} [Countable κ]

section any
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem root_none (M : ℕ) : root M 0 = 0 := by simp [root]

/-- **The interaction with one wave, pattern by pattern.** The matter does `g` on what had one quantum more, and the reverse of `g` on what had one quantum less, each time with the strength of the larger number of quanta. -/
theorem glow_at (g : W →L[ℂ] W) (N : κ → ℕ) (k : κ) (v : Field κ W) (n : κ →₀ ℕ) : glow (fun _ => g) N {k} v n = (root (N k) (n k + 1) : ℂ) • g (v (n + Finsupp.single k 1)) + (root (N k) (n k) : ℂ) • adjoint g (v (n - Finsupp.single k 1)) := by
  classical
  rw [glow_one, at_add, beside_at, hand_at, dim_at, dim_at, map_smul, Finsupp.add_apply, Finsupp.single_eq_same]
  congr 1
  by_cases h : n k = 0
  · rw [h, root_none, Complex.ofReal_zero, zero_smul, zero_smul]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + Finsupp.single k 1 := by
      refine ⟨n - Finsupp.single k 1, (tsub_add_cancel_of_le (Finsupp.le_def.mpr fun i => ?_)).symm⟩
      rw [Finsupp.single_apply]
      split_ifs with e
      · subst e; omega
      · exact Nat.zero_le _
    rw [Travels.hand_take, put_at, beside_at, add_tsub_cancel_right]

/-- The interaction with one wave is at most twice the size of what the matter does. -/
theorem glow_small (g : W →L[ℂ] W) (N : κ → ℕ) (k : κ) (v : Field κ W) : ‖glow (fun _ => g) N {k} v‖ ≤ 2 * ‖g‖ * ‖v‖ := by
  rw [glow_one]
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖beside (κ := κ) g (hand k (dim k (N k) v))‖ ≤ ‖g‖ * ‖v‖ := ((beside g).le_opNorm _).trans (mul_le_mul (Atomlight.beside_norm g) ((hand_small k _).trans (dim_small k _ v)) (norm_nonneg _) (norm_nonneg _))
  have a2 : ‖dim k (N k) (adjoint (hand k) (beside (κ := κ) (adjoint g) v))‖ ≤ ‖g‖ * ‖v‖ := by
    refine (dim_small k _ _).trans ?_
    rw [Travels.hand_take, Anyroom.put_norm]
    refine ((beside (adjoint g)).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((Atomlight.beside_norm _).trans ?_) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map]
  linarith

omit [CompleteSpace W] in
/-- The inner product of two states of a field is the sum over the patterns. -/
theorem inner_sum (x y : Field κ W) : ⟪x, y⟫_ℂ = ∑' n, ⟪x n, y n⟫_ℂ := by
  rw [L2.inner_def, integral_countable' (L2.integrable_inner x y)]
  simp [Measure.real]

omit [CompleteSpace W] in
/-- The squared length of a state of a field is the sum over the patterns. -/
theorem sq_sum (x : Field κ W) : (Summable fun n => ‖x n‖ ^ 2) ∧ ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  have i : Integrable (fun n => ‖x n‖ ^ 2) (Measure.count : Measure (κ →₀ ℕ)) := (Lp.memLp x).norm.integrable_sq
  refine ⟨?_, ?_⟩
  · have := integrable_count_iff.mp i
    simpa using this
  · rw [size_at, integral_countable' i]
    simp [Measure.real]

/-- A power of the hand takes several quanta out. -/
theorem hand_pow_at (k : κ) (m : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : (hand k ^ m) v n = v (n + Finsupp.single k m) := by
  induction m generalizing n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_apply, Finsupp.single_zero, add_zero]
  | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply, hand_at, ih, add_assoc, ← Finsupp.single_add, add_comm 1 m]

end any

section rungs

/-- The pattern with `m` quanta in the wave `k` and the quanta of `r` in all other waves. -/
noncomputable def rung (r : κ →₀ ℕ) (k : κ) (m : ℕ) : κ →₀ ℕ := r.erase k + Finsupp.single k m

omit [Countable κ] in
theorem rung_same (r : κ →₀ ℕ) (k : κ) (m : ℕ) : rung r k m k = m := by rw [rung, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same, zero_add]

omit [Countable κ] in
theorem rung_else (r : κ →₀ ℕ) {k i : κ} (h : i ≠ k) (m : ℕ) : rung r k m i = r i := by rw [rung, Finsupp.add_apply, Finsupp.erase_ne h, Finsupp.single_eq_of_ne h, add_zero]

omit [Countable κ] in
theorem rung_add (r : κ →₀ ℕ) (k : κ) (m j : ℕ) : rung r k m + Finsupp.single k j = rung r k (m + j) := by rw [rung, rung, add_assoc, ← Finsupp.single_add]

omit [Countable κ] in
theorem rung_sub (r : κ →₀ ℕ) (k : κ) {m : ℕ} (h : m ≠ 0) : rung r k m - Finsupp.single k 1 = rung r k (m - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [Nat.succ_eq_add_one, ← rung_add, add_tsub_cancel_right, Nat.add_sub_cancel]

omit [Countable κ] in
theorem rung_inj (r : κ →₀ ℕ) (k : κ) : Function.Injective (rung r k) := fun m j h => by
  have := DFunLike.congr_fun h k
  rwa [rung_same, rung_same] at this

omit [Countable κ] in
/-- A pattern that agrees with `r` outside of the wave `k` is one of these. -/
theorem rung_of {r n : κ →₀ ℕ} {k : κ} (h : ∀ i, i ≠ k → n i = r i) : n = rung r k (n k) := Finsupp.ext fun i => by
  by_cases e : i = k
  · rw [e, rung_same]
  · rw [rung_else r e, h i e]

omit [Countable κ] in
theorem rung_energy (f : κ → ℝ) (r : κ →₀ ℕ) (k : κ) (m : ℕ) : energy f (rung r k m) = energy f (r.erase k) + m * f k := by rw [rung, energy_add, energy_one]

end rungs

variable {f : κ → ℝ} {k : κ} {ω a E : ℝ} {N : κ → ℕ} {U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Φ : Field κ Two}

/-- **A state of the atom and the field that never changes has one energy.** The atom acts on the wave `k` through the full interaction. The law of the whole only multiplies the state by a number. Then this number turns at a fixed rate `E`, the energy. -/
theorem sharp_energy (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) : ∃ E : ℝ, ∀ t, U t Φ = turn (-E * t) • Φ :=
  sharp_turn (V := Field κ Two) (Lawstands.steady (Lawstands.field_group (Lawstands.beats_group ω)) hU) (Lawstands.law_cont (Lawstands.field_cont (Lawstands.beats_cont ω)) hU Φ) one rest

/-- Without the interaction, the atom in one level with a fixed pattern of quanta only turns, with the energy of the quanta and of the level. -/
theorem free_turns (f : κ → ℝ) (ω : ℝ) (n : κ →₀ ℕ) (b : Bool) (t : ℝ) : law f (beats ω) t (only n (level b)) = turn (-(energy f n + if b then ω else 0) * t) • only n (level b) := by
  rw [Atomlight.law_only, beats_level, Atomlight.only_smul, smul_smul, ← turn_add]
  congr 2
  cases b
  · simp
  · simp
    ring

/-- The equation of the energy for one amplitude. -/
theorem weighed (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) (n : κ →₀ ℕ) (b : Bool) : ((E - energy f n - (if b then ω else 0) : ℝ) : ℂ) * Φ n b = glow (fun _ => flip a) N {k} Φ n b := by
  have h := weighs (V := Field κ Two) hU (x := only n (level b)) (e := energy f n + if b then ω else 0) (free_turns f ω n b) rest
  rw [only_inner, only_inner, level_in, level_in] at h
  rw [← h, sub_sub]

/-- **The equation of the energy, pattern by pattern.** What the energy of the atom and the interaction do to the state is, at each pattern, the state times the difference between the energy `E` and the energy of the quanta. The energy of the quanta has no largest value, so this is stated for each pattern. -/
theorem balance (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) (n : κ →₀ ℕ) : ((E - energy f n : ℝ) : ℂ) • Φ n = ((ω : ℂ) • beside upper Φ + glow (fun _ => flip a) N {k} Φ) n := by
  refine same fun b => ?_
  have h := weighed hU rest n b
  simp only [at_add, at_smul, beside_at, upper_at, ← h]
  cases b
  · simp
  · simp
    ring

/-- The equation of the energy between one number of quanta, the next and the one before. -/
theorem steps (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) (r : κ →₀ ℕ) (m : ℕ) (b : Bool) :
    ((E - energy f (r.erase k) - f k * m - (if b then ω else 0) : ℝ) : ℂ) * Φ (rung r k m) b = ((a * root (N k) (m + 1) : ℝ) : ℂ) * Φ (rung r k (m + 1)) (!b) + ((a * root (N k) m : ℝ) : ℂ) * Φ (rung r k (m - 1)) (!b) := by
  have h := weighed hU rest (rung r k m) b
  rw [glow_at, at_add, at_smul, at_smul, flip_sym, flip_at, flip_at, rung_same, rung_add, rung_energy] at h
  have e : (root (N k) m : ℂ) • ((a : ℂ) * Φ (rung r k m - Finsupp.single k 1) (!b)) = ((a * root (N k) m : ℝ) : ℂ) * Φ (rung r k (m - 1)) (!b) := by
    by_cases z : m = 0
    · rw [z, root_none]; simp
    · rw [rung_sub r k z, smul_eq_mul]; push_cast; ring
  rw [e, smul_eq_mul] at h
  push_cast at h ⊢
  linear_combination h

/-- **The state in numbers of quanta.** The state `Φ` has the length one and the energy `E`, and all waves except `k` have fixed numbers of quanta, those of `n₀`. Its amplitudes for "atom up, `m` quanta in the wave `k`" and "atom down, `m` quanta" obey the two equations of `Backforth.Sharp`, with the energy that is left for the atom and the wave `k`. -/
theorem ladder (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (one : ‖Φ‖ = 1) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) :
    Backforth.Sharp (f k) ω a (E - energy f (n₀.erase k)) (N k) (fun m => Φ (rung n₀ k m) true) (fun m => Φ (rung n₀ k m) false) := by
  obtain ⟨s, t⟩ := sq_sum Φ
  have sup : (Function.support fun n => ‖Φ n‖ ^ 2) ⊆ Set.range (rung n₀ k) := fun n hn => ⟨n k, (rung_of (fixed n fun z => hn (by simp [z]))).symm⟩
  have s' : Summable fun m => ‖Φ (rung n₀ k m)‖ ^ 2 := s.comp_injective (rung_inj n₀ k)
  have t' : ∑' m, ‖Φ (rung n₀ k m)‖ ^ 2 = 1 := by rw [(rung_inj n₀ k).tsum_eq sup, ← t, one, one_pow]
  have su : Summable fun m => ‖Φ (rung n₀ k m) true‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => by rw [two_norm (Φ (rung n₀ k m))]; exact le_add_of_nonneg_right (sq_nonneg _)) s'
  have sd : Summable fun m => ‖Φ (rung n₀ k m) false‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => by rw [two_norm (Φ (rung n₀ k m))]; exact le_add_of_nonneg_left (sq_nonneg _)) s'
  refine ⟨su, sd, ?_, fun m => ?_, fun m => ?_⟩
  · rw [← su.tsum_add sd, ← t']
    exact tsum_congr fun m => (two_norm _).symm
  · have h := steps (a := a) (N := N) hU rest n₀ m true
    simpa using h
  · have h := steps (a := a) (N := N) hU rest n₀ m false
    simpa using h

/-- **The level of the atom and a power of the hand.** In a state in which all waves except `k` have fixed numbers of quanta, the connection of "the atom is up" with `m` steps of the hand of the wave `k` is the sum of the products of the amplitudes for "up" at numbers of quanta that differ by `m`. -/
theorem tie {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) (m : ℕ) : ⟪Φ, (hand k ^ m) (beside upper Φ)⟫_ℂ = ∑' n, conj (Φ (rung n₀ k n) true) * Φ (rung n₀ k (n + m)) true := by
  rw [inner_sum]
  have sup : (Function.support fun n => ⟪Φ n, (hand k ^ m) (beside upper Φ) n⟫_ℂ) ⊆ Set.range (rung n₀ k) := fun n hn => ⟨n k, (rung_of (fixed n fun z => hn (by simp [z]))).symm⟩
  rw [← (rung_inj n₀ k).tsum_eq sup]
  refine tsum_congr fun j => ?_
  rw [hand_pow_at, beside_at, rung_add, upper, Friedmann.step_at, inner_smul_right, level_in, in_level, mul_comm]

/-- The same for the reverse of the power of the hand, as `Swings.change` asks for it. -/
theorem tie_back {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) (m : ℕ) : ⟪Φ, adjoint (hand (W := Two) k ^ m) (beside upper Φ)⟫_ℂ = conj (∑' n, conj (Φ (rung n₀ k n) true) * Φ (rung n₀ k (n + m)) true) := by
  have c : Commute (beside (κ := κ) upper) (hand (W := Two) k ^ m) := by
    rw [Travels.hand_take]
    exact (Waveclocks.beside_take (κ := κ) upper _).pow_right m
  have sym : adjoint (beside (κ := κ) upper) = beside upper := by rw [Atomlight.beside_star, upper_sym]
  have key : ∀ b P : Field κ Two →L[ℂ] Field κ Two, P * b = b * P → adjoint P = P → ⟪Φ, adjoint b (P Φ)⟫_ℂ = conj ⟪Φ, b (P Φ)⟫_ℂ := fun b P com sym => back_inner b P com sym Φ
  rw [key _ _ c.eq sym, tie fixed]

end field

#print axioms even_turn
#print axioms sharp_turn
#print axioms weighs
#print axioms back_inner
#print axioms level_at
#print axioms level_in
#print axioms in_level
#print axioms flip_at
#print axioms flip_sym
#print axioms upper_at
#print axioms upper_sym
#print axioms upper_small
#print axioms two_norm
#print axioms flip_norm
#print axioms flip_small
#print axioms root_none
#print axioms glow_at
#print axioms glow_small
#print axioms inner_sum
#print axioms sq_sum
#print axioms hand_pow_at
#print axioms rung_same
#print axioms rung_else
#print axioms rung_add
#print axioms rung_sub
#print axioms rung_inj
#print axioms rung_of
#print axioms rung_energy
#print axioms sharp_energy
#print axioms free_turns
#print axioms weighed
#print axioms balance
#print axioms steps
#print axioms ladder
#print axioms tie
#print axioms tie_back
end Inquanta
