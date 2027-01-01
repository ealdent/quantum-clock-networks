import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- One gravitational wave in a bell-shaped state. Only the algebra of its
   amplitude h and its motion p is used, so the states can be those of any
   number of waves. -/
namespace Quiet
open Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The amplitude h of a wave and its motion p. -/
structure Wave (h p : Module.End ℂ F) : Prop where
  h_sym : ∀ x y, inner ℂ (h x) y = inner ℂ x (h y)
  p_sym : ∀ x y, inner ℂ (p x) y = inner ℂ x (p y)
  swap : p * h = h * p - I • 1

/-- The state g is a bell curve exp(-z h²/2) in this wave. -/
def Bell (h p : Module.End ℂ F) (z : ℂ) (g : F) : Prop := p g = (I * z) • h g

variable {h p : Module.End ℂ F} {z : ℂ}

/-- What commutes with a wave keeps its bell curve. -/
theorem Bell.keep {g : F} (b : Bell h p z g) {T : Module.End ℂ F} (ch : Commute T h) (cp : Commute T p) : Bell h p z (T g) := by
  have e1 : p (T g) = T (p g) := (LinearMap.congr_fun cp.eq g).symm
  have e2 : h (T g) = T (h g) := (LinearMap.congr_fun ch.eq g).symm
  rw [Bell, e1, e2, b, map_smul]

theorem Bell.smul {g : F} (b : Bell h p z g) (c : ℂ) : Bell h p z (c • g) := by
  rw [Bell, map_smul, map_smul, b, smul_comm]

theorem swap_at (w : Wave h p) (x : F) : p (h x) = h (p x) - I • x := by
  have := LinearMap.congr_fun w.swap x
  simpa using this

theorem swaps (w : Wave h p) (n : ℕ) (x : F) : p ((h ^ (n + 1)) x) = (h ^ (n + 1)) (p x) - (I * (n + 1)) • (h ^ n) x := by
  induction n with
  | zero => simp [swap_at w]
  | succ n ih =>
    have e : ∀ m, ∀ y : F, (h ^ (m + 1)) y = h ((h ^ m) y) := fun m y => by rw [pow_succ', Module.End.mul_apply]
    rw [e (n + 1), swap_at w, ih, map_sub, map_smul, ← e (n + 1), ← e n]
    push_cast
    module

theorem pow_sym (w : Wave h p) (n : ℕ) (x y : F) : inner ℂ ((h ^ n) x) y = inner ℂ x ((h ^ n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, w.h_sym, ih, ← Module.End.mul_apply, ← pow_succ, pow_succ']

/-- The rule behind all averages below. -/
theorem rule (w : Wave h p) {v : F} (hv : Bell h p z v) (x : F) :
    I * inner ℂ v x = inner ℂ v (h (p x)) + I * (starRingEnd ℂ) z * inner ℂ v (h (h x)) := by
  have e := swap_at w x
  have a : inner ℂ v (p (h x)) = -(I * (starRingEnd ℂ) z) * inner ℂ v (h (h x)) := by
    rw [← w.p_sym, hv, inner_smul_left, w.h_sym]
    simp only [map_mul, conj_I]; ring
  have b : inner ℂ v (h (p x)) - I * inner ℂ v x = inner ℂ v (p (h x)) := by rw [e, inner_sub_right, inner_smul_right]
  rw [a] at b
  linear_combination -b

/-- The averages of the powers of h between two states with the same bell curve. -/
theorem mean_two (w : Wave h p) {v u : F} (hv : Bell h p z v) (hu : Bell h p z u) :
    ((2 * z.re : ℝ) : ℂ) * inner ℂ v ((h ^ 2) u) = inner ℂ v u := by
  have r := rule w hv u
  rw [hu, map_smul, inner_smul_right, show h (h u) = (h ^ 2) u by rw [pow_two]; rfl] at r
  have c : z + (starRingEnd ℂ) z = ((2 * z.re : ℝ) : ℂ) := by rw [add_conj]
  rw [← c]
  have : I * ((z + (starRingEnd ℂ) z) * inner ℂ v ((h ^ 2) u)) = I * inner ℂ v u := by rw [r]; ring
  exact mul_left_cancel₀ I_ne_zero this

theorem mean_next (w : Wave h p) {v u : F} (hv : Bell h p z v) (hu : Bell h p z u) (n : ℕ) :
    ((2 * z.re : ℝ) : ℂ) * inner ℂ v ((h ^ (n + 3)) u) = (n + 2) * inner ℂ v ((h ^ (n + 1)) u) := by
  have r := rule w hv ((h ^ (n + 1)) u)
  have s := swaps w n u
  have e : ∀ m, ∀ y : F, h ((h ^ m) y) = (h ^ (m + 1)) y := fun m y => by rw [pow_succ', Module.End.mul_apply]
  have e' : (h ^ (n + 1)) (h u) = (h ^ (n + 2)) u := by rw [pow_succ h (n + 1), Module.End.mul_apply]
  rw [s, hu, map_smul, e', map_sub, map_smul, map_smul, e, e, e, e, inner_sub_right, inner_smul_right, inner_smul_right] at r
  have c : z + (starRingEnd ℂ) z = ((2 * z.re : ℝ) : ℂ) := by rw [add_conj]
  rw [← c]
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination -r

/-- The mean square of the amplitude. -/
noncomputable def mean (z : ℂ) : ℝ := (2 * z.re)⁻¹

theorem mean_pos (z0 : 0 < z.re) : 0 < mean z := by unfold mean; positivity

theorem means (w : Wave h p) (z0 : 0 < z.re) {v u : F} (hv : Bell h p z v) (hu : Bell h p z u) :
    inner ℂ v ((h ^ 2) u) = mean z * inner ℂ v u ∧ inner ℂ v ((h ^ 4) u) = 3 * (mean z : ℂ) ^ 2 * inner ℂ v u ∧
      inner ℂ v ((h ^ 6) u) = 15 * (mean z : ℂ) ^ 3 * inner ℂ v u ∧ inner ℂ v ((h ^ 8) u) = 105 * (mean z : ℂ) ^ 4 * inner ℂ v u := by
  have n : (mean z : ℂ) * ((2 * z.re : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, mean, inv_mul_cancel₀ (by positivity), ofReal_one]
  have m2 := mean_two w hv hu
  have m4 := mean_next w hv hu 1
  have m6 := mean_next w hv hu 3
  have m8 := mean_next w hv hu 5
  norm_num at m4 m6 m8
  rw [show (2 * (z.re : ℂ)) = ((2 * z.re : ℝ) : ℂ) by push_cast; ring] at m4 m6 m8
  have a2 : inner ℂ v ((h ^ 2) u) = mean z * inner ℂ v u := by rw [← m2, ← mul_assoc, n, one_mul]
  have a4 : inner ℂ v ((h ^ 4) u) = 3 * (mean z : ℂ) ^ 2 * inner ℂ v u := by
    linear_combination (mean z : ℂ) * m4 + 3 * (mean z : ℂ) * a2 - inner ℂ v ((h ^ 4) u) * n
  have a6 : inner ℂ v ((h ^ 6) u) = 15 * (mean z : ℂ) ^ 3 * inner ℂ v u := by
    linear_combination (mean z : ℂ) * m6 + 5 * (mean z : ℂ) * a4 - inner ℂ v ((h ^ 6) u) * n
  refine ⟨a2, a4, a6, ?_⟩
  linear_combination (mean z : ℂ) * m8 + 7 * (mean z : ℂ) * a6 - inner ℂ v ((h ^ 8) u) * n

/-- The square of the amplitude, without its mean. -/
noncomputable def off (h : Module.End ℂ F) (z : ℂ) : Module.End ℂ F := h ^ 2 - ((mean z : ℝ) : ℂ) • 1

theorem off_at (x : F) : off h z x = (h ^ 2) x - ((mean z : ℝ) : ℂ) • x := rfl

theorem off_sym (w : Wave h p) (x y : F) : inner ℂ (off h z x) y = inner ℂ x (off h z y) := by
  rw [off_at, off_at, inner_sub_left, inner_sub_right, pow_sym w, inner_smul_left, inner_smul_right, conj_ofReal]

theorem pow_pow (a b : ℕ) (x : F) : (h ^ a) ((h ^ b) x) = (h ^ (a + b)) x := by rw [← Module.End.mul_apply, ← pow_add]

/-- It averages to zero, also between two different states with this bell curve. -/
theorem off_mean (w : Wave h p) (z0 : 0 < z.re) {v u : F} (hv : Bell h p z v) (hu : Bell h p z u) : inner ℂ v (off h z u) = 0 := by
  rw [off_at, inner_sub_right, inner_smul_right, (means w z0 hv hu).1, sub_self]

/-- Its spread. -/
theorem off_two (w : Wave h p) (z0 : 0 < z.re) {v u : F} (hv : Bell h p z v) (hu : Bell h p z u) :
    inner ℂ (off h z v) (off h z u) = 2 * (mean z : ℂ) ^ 2 * inner ℂ v u := by
  obtain ⟨m2, m4, -, -⟩ := means w z0 hv hu
  rw [off_sym w, off_at (off h z u), off_at u, map_sub, map_smul, pow_pow]
  simp only [inner_sub_right, inner_smul_right, m2, m4, show 2 + 2 = 4 from rfl]
  ring

theorem off_four (w : Wave h p) (z0 : 0 < z.re) {v u : F} (hv : Bell h p z v) (hu : Bell h p z u) :
    inner ℂ (off h z (off h z v)) (off h z (off h z u)) = 60 * (mean z : ℂ) ^ 4 * inner ℂ v u := by
  obtain ⟨m2, m4, m6, m8⟩ := means w z0 hv hu
  rw [off_sym w, off_sym w]
  simp only [off_at, map_sub, map_smul, pow_pow, inner_sub_right, inner_smul_right, show 2 + 2 = 4 from rfl, show 2 + 4 = 6 from rfl, show 2 + 6 = 8 from rfl, m2, m4, m6, m8]
  ring

theorem norm_of {x : F} {u : F} {c : ℝ} (c0 : 0 ≤ c) (h : inner ℂ x x = ((c ^ 2 : ℝ) : ℂ) * inner ℂ u u) : ‖x‖ = c * ‖u‖ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have : ‖x‖ ^ 2 = (c * ‖u‖) ^ 2 := by
    have h' : ((‖x‖ ^ 2 : ℝ) : ℂ) = (((c * ‖u‖) ^ 2 : ℝ) : ℂ) := by push_cast at h ⊢; rw [mul_pow]; exact h
    exact_mod_cast h'
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this

theorem off_norm (w : Wave h p) (z0 : 0 < z.re) {u : F} (hu : Bell h p z u) : ‖off h z u‖ = Real.sqrt 2 * mean z * ‖u‖ := by
  refine norm_of (by have := mean_pos z0; positivity) ?_
  rw [off_two w z0 hu hu, mul_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

theorem off_off_norm (w : Wave h p) (z0 : 0 < z.re) {u : F} (hu : Bell h p z u) : ‖off h z (off h z u)‖ = Real.sqrt 60 * mean z ^ 2 * ‖u‖ := by
  refine norm_of (by have := mean_pos z0; positivity) ?_
  rw [off_four w z0 hu hu, mul_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

theorem sq_norm (w : Wave h p) (z0 : 0 < z.re) {u : F} (hu : Bell h p z u) : ‖(h ^ 2) u‖ = Real.sqrt 3 * mean z * ‖u‖ := by
  refine norm_of (by have := mean_pos z0; positivity) ?_
  rw [pow_sym w, pow_pow, (means w z0 hu hu).2.1, mul_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

/-- The energy of a wave: α for the motion and β for the shape. Its mean in
    the bell curve is the share. -/
noncomputable def share (α β : ℝ) (z : ℂ) : ℝ := (α * ‖z‖ ^ 2 + β) * mean z
noncomputable def act (h p : Module.End ℂ F) (α β : ℝ) (z : ℂ) : Module.End ℂ F :=
  ((α : ℝ) : ℂ) • p ^ 2 + ((β : ℝ) : ℂ) • h ^ 2 - ((share α β z : ℝ) : ℂ) • 1
noncomputable def lam (α β : ℝ) (z : ℂ) : ℂ := β - α * z ^ 2

theorem p_two (w : Wave h p) {u : F} (hu : Bell h p z u) : (p ^ 2) u = z • u - (z ^ 2) • (h ^ 2) u := by
  rw [pow_two, Module.End.mul_apply, hu, map_smul, swap_at w, hu, map_smul, pow_two h, Module.End.mul_apply, smul_sub, smul_smul, smul_smul]
  have e1 : I * z * (I * z) = -z ^ 2 := by linear_combination z ^ 2 * I_mul_I
  have e2 : I * z * I = -z := by linear_combination z * I_mul_I
  rw [e1, e2]; module

/-- **In its bell curve the energy is its mean and a multiple of the spread.** -/
theorem act_is (w : Wave h p) (z0 : 0 < z.re) {α β : ℝ} {u : F} (hu : Bell h p z u) : act h p α β z u = lam α β z • off h z u := by
  have e : act h p α β z u = ((α : ℝ) : ℂ) • (p ^ 2) u + ((β : ℝ) : ℂ) • (h ^ 2) u - ((share α β z : ℝ) : ℂ) • u := rfl
  have k : α * z - share α β z = -(lam α β z * mean z) := by
    have n : (mean z : ℂ) * (z + (starRingEnd ℂ) z) = 1 := by
      rw [add_conj, ← ofReal_mul, mean, inv_mul_cancel₀ (by positivity), ofReal_one]
    have s : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by rw [mul_conj, normSq_eq_norm_sq]
    rw [share, lam, ofReal_mul, ofReal_add, ofReal_mul, s]
    linear_combination -(α * z) * n
  rw [e, p_two w hu, off_at]
  have : ((α : ℝ) : ℂ) • (z • u - z ^ 2 • (h ^ 2) u) + ((β : ℝ) : ℂ) • (h ^ 2) u - ((share α β z : ℝ) : ℂ) • u = (β - α * z ^ 2) • (h ^ 2) u + (α * z - share α β z) • u := by module
  rw [this, k, lam]; module

theorem act_sym (w : Wave h p) (α β : ℝ) (x y : F) : inner ℂ (act h p α β z x) y = inner ℂ x (act h p α β z y) := by
  have e : ∀ x, act h p α β z x = ((α : ℝ) : ℂ) • p (p x) + ((β : ℝ) : ℂ) • h (h x) - ((share α β z : ℝ) : ℂ) • x := fun x => by simp [act, pow_two]
  rw [e, e]
  simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, w.p_sym, w.h_sym]

/-- The energy itself is at least minus the share. -/
theorem act_low (w : Wave h p) {α β : ℝ} (x : F) :
    (inner ℂ x (act h p α β z x)).re = α * ‖p x‖ ^ 2 + β * ‖h x‖ ^ 2 - share α β z * ‖x‖ ^ 2 := by
  have e : act h p α β z x = ((α : ℝ) : ℂ) • p (p x) + ((β : ℝ) : ℂ) • h (h x) - ((share α β z : ℝ) : ℂ) • x := by simp [act, pow_two]
  have n : ∀ y : F, (inner ℂ y y).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  rw [e, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, ← w.p_sym, ← w.h_sym, sub_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, n, n, n]

variable {α β : ℝ}

theorem share_nonneg (α0 : 0 ≤ α) (β0 : 0 ≤ β) (z0 : 0 < z.re) : 0 ≤ share α β z := by
  have := mean_pos z0; unfold share; positivity

theorem lam_le (α0 : 0 ≤ α) (β0 : 0 ≤ β) (z0 : 0 < z.re) : ‖lam α β z‖ * mean z ≤ share α β z := by
  refine mul_le_mul_of_nonneg_right ?_ (mean_pos z0).le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg α0, Real.norm_of_nonneg β0]; linarith

/-- The share of the motion alone. -/
theorem half_le (β0 : 0 ≤ β) (z0 : 0 < z.re) : α * ‖z‖ ^ 2 * mean z ≤ share α β z := by
  have := mul_nonneg β0 (mean_pos z0).le
  unfold share; linarith

theorem act_norm (w : Wave h p) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (z0 : 0 < z.re) {u : F} (hu : Bell h p z u) : ‖act h p α β z u‖ ≤ Real.sqrt 2 * share α β z * ‖u‖ := by
  rw [act_is w z0 hu, norm_smul, off_norm w z0 hu]
  have := lam_le α0 β0 z0
  calc ‖lam α β z‖ * (Real.sqrt 2 * mean z * ‖u‖) = Real.sqrt 2 * ‖u‖ * (‖lam α β z‖ * mean z) := by ring
    _ ≤ Real.sqrt 2 * ‖u‖ * share α β z := by gcongr
    _ = _ := by ring

theorem act_off (w : Wave h p) {u : F} (hu : Bell h p z u) :
    act h p α β z (off h z u) = off h z (act h p α β z u) + ((α : ℝ) : ℂ) • ((4 * z) • (h ^ 2) u - (2 : ℂ) • u) := by
  have e : ∀ x, act h p α β z x = ((α : ℝ) : ℂ) • p (p x) + ((β : ℝ) : ℂ) • (h ^ 2) x - ((share α β z : ℝ) : ℂ) • x := fun x => by simp [act, pow_two]
  have s : p (p ((h ^ 2) u)) = (h ^ 2) (p (p u)) + (4 * z) • (h ^ 2) u - (2 : ℂ) • u := by
    have s1 := swaps w 1 u
    have s2 := swaps w 1 (p u)
    norm_num at s1 s2
    have e2 : h (p u) = (I * z) • (h ^ 2) u := by rw [hu, map_smul, pow_two]; rfl
    have i1 : I * 2 * (I * z) = -(2 * z) := by linear_combination 2 * z * I_mul_I
    have i2 : I * 2 * I = -2 := by linear_combination 2 * I_mul_I
    rw [s1, map_sub, map_smul, s2, swap_at w, e2, smul_sub, smul_smul, smul_smul, i1, i2]; module
  simp only [e, off_at, map_sub, map_add, map_smul, s]
  module

/-- The square of the energy of one wave in its bell curve. -/
theorem act_act_norm (w : Wave h p) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (z0 : 0 < z.re) {u : F} (hu : Bell h p z u) :
    ‖act h p α β z (act h p α β z u)‖ ≤ 30 * share α β z ^ 2 * ‖u‖ := by
  have m0 := mean_pos z0
  have E0 := share_nonneg (z := z) α0 β0 z0
  set E := share α β z with hE
  set m := mean z with hm
  have l := lam_le α0 β0 z0
  have hf := half_le (α := α) β0 z0
  rw [← hE, ← hm] at l hf
  have two : 2 * z.re * m = 1 := by rw [hm, mean, mul_inv_cancel₀ (by positivity)]
  have zn : z.re ≤ ‖z‖ := re_le_norm z
  -- the two mixed bounds
  have l' : ‖lam α β z‖ ≤ 2 * z.re * E := by
    calc ‖lam α β z‖ = (2 * z.re) * (‖lam α β z‖ * m) := by rw [show 2 * z.re * (‖lam α β z‖ * m) = ‖lam α β z‖ * (2 * z.re * m) by ring, two, mul_one]
      _ ≤ 2 * z.re * E := by gcongr
  have b1 : ‖lam α β z‖ * (α * ‖z‖ * m) ≤ 2 * E ^ 2 := by
    calc ‖lam α β z‖ * (α * ‖z‖ * m) ≤ 2 * ‖z‖ * E * (α * ‖z‖ * m) := by
          refine mul_le_mul_of_nonneg_right (l'.trans ?_) (by positivity)
          gcongr
      _ = 2 * E * (α * ‖z‖ ^ 2 * m) := by ring
      _ ≤ 2 * E * E := by gcongr
      _ = _ := by ring
  have b2 : ‖lam α β z‖ * α ≤ 4 * E ^ 2 := by
    calc ‖lam α β z‖ * α ≤ 2 * z.re * E * α := by gcongr
      _ = 2 * z.re * E * α * (2 * z.re * m) := by rw [two, mul_one]
      _ = 4 * E * (α * z.re ^ 2 * m) := by ring
      _ ≤ 4 * E * (α * ‖z‖ ^ 2 * m) := by gcongr
      _ ≤ 4 * E * E := by gcongr
      _ = _ := by ring
  rw [act_is w z0 hu, map_smul, act_off w hu, act_is w z0 hu, map_smul]
  have s60 : Real.sqrt 60 ≤ 31 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have s3 : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have n1 : ‖lam α β z • off h z (off h z u)‖ ≤ ‖lam α β z‖ * (31 / 4 * m ^ 2 * ‖u‖) := by
    rw [norm_smul, off_off_norm w z0 hu]; gcongr
  have n2 : ‖((α : ℝ) : ℂ) • ((4 * z) • (h ^ 2) u - (2 : ℂ) • u)‖ ≤ α * (4 * ‖z‖ * (7 / 4 * m * ‖u‖) + 2 * ‖u‖) := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg α0]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) α0
    rw [norm_smul, norm_smul, sq_norm w z0 hu, norm_mul]
    norm_num
    gcongr
  have lm : (‖lam α β z‖ * m) ^ 2 ≤ E ^ 2 := by gcongr
  have u0 := norm_nonneg u
  calc _ ≤ ‖lam α β z‖ * (‖lam α β z‖ * (31 / 4 * m ^ 2 * ‖u‖) + α * (4 * ‖z‖ * (7 / 4 * m * ‖u‖) + 2 * ‖u‖)) := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add n1 n2)) (norm_nonneg _)
    _ = (31 / 4 * (‖lam α β z‖ * m) ^ 2 + 7 * (‖lam α β z‖ * (α * ‖z‖ * m)) + 2 * (‖lam α β z‖ * α)) * ‖u‖ := by ring
    _ ≤ (31 / 4 * E ^ 2 + 7 * (2 * E ^ 2) + 2 * (4 * E ^ 2)) * ‖u‖ := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg E) u0]

/-- **There is a lowest share.** In every state the energy is at least √(αβ). -/
theorem lowest (w : Wave h p) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (x : F) : Real.sqrt (α * β) * ‖x‖ ^ 2 ≤ α * ‖p x‖ ^ 2 + β * ‖h x‖ ^ 2 := by
  have c : I * inner ℂ x x = inner ℂ (h x) (p x) - inner ℂ (p x) (h x) := by
    rw [w.h_sym, w.p_sym, swap_at w, inner_sub_right, inner_smul_right]; ring
  have n : ‖x‖ ^ 2 ≤ 2 * (‖p x‖ * ‖h x‖) := by
    have a := congrArg norm c
    have k : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K, norm_pow]; congr 1; exact (Complex.norm_real _).trans (norm_norm x)
    rw [norm_mul, norm_I, one_mul, k] at a
    rw [a]
    refine (norm_sub_le _ _).trans ?_
    have := norm_inner_le_norm (𝕜 := ℂ) (h x) (p x)
    have := norm_inner_le_norm (𝕜 := ℂ) (p x) (h x)
    linarith [mul_comm ‖h x‖ ‖p x‖]
  have r : Real.sqrt (α * β) = Real.sqrt α * Real.sqrt β := Real.sqrt_mul α0 β
  have a := Real.sq_sqrt α0
  have b := Real.sq_sqrt β0
  calc Real.sqrt (α * β) * ‖x‖ ^ 2 ≤ Real.sqrt (α * β) * (2 * (‖p x‖ * ‖h x‖)) := by gcongr
    _ = 2 * (Real.sqrt α * ‖p x‖) * (Real.sqrt β * ‖h x‖) := by rw [r]; ring
    _ ≤ (Real.sqrt α * ‖p x‖) ^ 2 + (Real.sqrt β * ‖h x‖) ^ 2 := two_mul_le_add_sq _ _
    _ = _ := by rw [mul_pow, mul_pow, a, b]

/-- So the share of a wave cannot be made smaller by a choice of its state. -/
theorem share_low (α0 : 0 ≤ α) (β0 : 0 ≤ β) (z0 : 0 < z.re) : Real.sqrt (α * β) ≤ share α β z := by
  have m0 := mean_pos z0
  have two : 2 * z.re * mean z = 1 := by rw [mean, mul_inv_cancel₀ (by positivity)]
  have a := Real.sq_sqrt α0
  have b := Real.sq_sqrt β0
  have zn : z.re ≤ ‖z‖ := re_le_norm z
  rw [Real.sqrt_mul α0]
  calc Real.sqrt α * Real.sqrt β = 2 * (Real.sqrt α * z.re) * Real.sqrt β * mean z := by linear_combination -(Real.sqrt α * Real.sqrt β) * two
    _ ≤ 2 * (Real.sqrt α * ‖z‖) * Real.sqrt β * mean z := by gcongr
    _ ≤ ((Real.sqrt α * ‖z‖) ^ 2 + Real.sqrt β ^ 2) * mean z := mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) m0.le
    _ = _ := by rw [mul_pow, a, b, share]

#print axioms means
#print axioms act_is
#print axioms act_norm
#print axioms act_act_norm
#print axioms lowest
#print axioms share_low
end Quiet
