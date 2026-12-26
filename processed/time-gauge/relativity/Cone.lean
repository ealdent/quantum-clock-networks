import Turn
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/- Which points of space and time can be put in order by a rule on which
   all observers agree. Here ε is 1/c², where c is the speed of light. -/
namespace Cone
open Turn Matrix

/-- A place in space and time, as one of the vectors on which moves act. -/
def pt (t x y w : ℝ) : Fin 5 → ℝ := ![t, x, y, w, 1]

/-- A rule for "p is before q" on which observers agree, whatever their
    place, direction and velocity, and which never says both that p is
    before q and that q is before p. -/
structure Agreed {ε : ℝ} (h : 0 ≤ ε) (R : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) : Prop where
  same : ∀ g : Sym h, ∀ p q, R p q → R ((g : Moves).val *ᵥ p) ((g : Moves).val *ᵥ q)
  one_way : ∀ p q, R p q → ¬ R q p

macro "vecs" : tactic =>
  `(tactic| (ext i; fin_cases i <;> simp [pt, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]))

theorem S_pt (t x y w t' x' y' w' : ℝ) :
    S t x y w *ᵥ pt t' x' y' w' = pt (t' + t) (x' + x) (y' + y) (w' + w) := by
  unfold S; vecs
theorem Z_pt (θ t x y w : ℝ) : Z θ *ᵥ pt t x y w =
    pt t (Real.cos θ * x - Real.sin θ * y) (Real.sin θ * x + Real.cos θ * y) w := by
  unfold Z; vecs; ring
theorem A_pt (θ t x y w : ℝ) : A θ *ᵥ pt t x y w =
    pt t x (Real.cos θ * y - Real.sin θ * w) (Real.sin θ * y + Real.cos θ * w) := by
  unfold A; vecs; ring
theorem B_pt (ε u t x y w : ℝ) : B ε u *ᵥ pt t x y w =
    pt (√(1 + ε * u ^ 2) * t + ε * u * x) (u * t + √(1 + ε * u ^ 2) * x) y w := by
  unfold B; vecs

variable {ε : ℝ} {h : 0 ≤ ε} {R : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop}

/-! ## What cannot be ordered -/

/-- Two events at the same time: half a turn about the middle exchanges them. -/
theorem same_time (a : Agreed h R) (r : ℝ) : ¬ R (pt 0 0 0 0) (pt 0 r 0 0) := fun o => by
  have h1 := a.same (gs h 0 r 0 0) _ _ (a.same (gz h Real.pi) _ _ o)
  change R (S _ _ _ _ *ᵥ (Z _ *ᵥ _)) (S _ _ _ _ *ᵥ (Z _ *ᵥ _)) at h1
  simp only [Z_pt, S_pt, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    neg_mul, one_mul, neg_add_cancel] at h1
  exact a.one_way _ _ o h1

/-- A rotation that brings a direction onto an axis. -/
theorem to_axis (x y : ℝ) : ∃ θ r, 0 ≤ r ∧ r ^ 2 = x ^ 2 + y ^ 2 ∧
    Real.cos θ * x - Real.sin θ * y = r ∧ Real.sin θ * x + Real.cos θ * y = 0 := by
  let c : ℂ := ⟨x, y⟩
  have hx : ‖c‖ * Real.cos c.arg = x := Complex.norm_mul_cos_arg c
  have hy : ‖c‖ * Real.sin c.arg = y := Complex.norm_mul_sin_arg c
  have one := Real.sin_sq_add_cos_sq c.arg
  refine ⟨-c.arg, ‖c‖, norm_nonneg _, ?_, ?_, ?_⟩
  · linear_combination (-(‖c‖ ^ 2)) * one + (‖c‖ * Real.cos c.arg + x) * hx + (‖c‖ * Real.sin c.arg + y) * hy
  · rw [Real.cos_neg, Real.sin_neg]
    linear_combination ‖c‖ * one - Real.cos c.arg * hx - Real.sin c.arg * hy
  · rw [Real.cos_neg, Real.sin_neg]
    linear_combination Real.sin c.arg * hx - Real.cos c.arg * hy

/-- A velocity for which two events too far apart for light are at the same time. -/
theorem same_for_some {t r : ℝ} (r0 : 0 ≤ r) (far : t ^ 2 < ε * r ^ 2) (h : 0 ≤ ε) :
    ∃ u, √(1 + ε * u ^ 2) * t + ε * u * r = 0 := by
  have e0 : 0 < ε := lt_of_le_of_ne h fun e => by
    rw [← e, zero_mul] at far; exact absurd far (not_lt.mpr (sq_nonneg t))
  have d0 : 0 < ε * (ε * r ^ 2 - t ^ 2) := mul_pos e0 (by linarith)
  have dd := Real.sq_sqrt d0.le
  have dp := Real.sqrt_pos.mpr d0
  set d := √(ε * (ε * r ^ 2 - t ^ 2)) with hd
  refine ⟨-t / d, ?_⟩
  have : √(1 + ε * (-t / d) ^ 2) = ε * r / d := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (mul_pos e0 (lt_of_le_of_ne r0 fun e => by
      rw [← e] at far; nlinarith [sq_nonneg t])) dp)]
    field_simp
    linear_combination (-1 : ℝ) * dd
  rw [this]; ring

/-- **Only events that light could connect, or something slower.** If a rule
    on which observers agree puts two events in order, they are at different
    times and the distance between them is at most what light covers. -/
theorem cone (a : Agreed h R) {t x y w t' x' y' w' : ℝ} (o : R (pt t x y w) (pt t' x' y' w')) :
    t' ≠ t ∧ ε * ((x' - x) ^ 2 + (y' - y) ^ 2 + (w' - w) ^ 2) ≤ (t' - t) ^ 2 := by
  have h1 := a.same (gs h (-t) (-x) (-y) (-w)) _ _ o
  change R (S _ _ _ _ *ᵥ _) (S _ _ _ _ *ᵥ _) at h1
  simp only [S_pt, add_neg_cancel, ← sub_eq_add_neg] at h1
  obtain ⟨θ, r, r0, e, c, s⟩ := to_axis (y' - y) (w' - w)
  have h2 := a.same (ga h θ) _ _ h1
  change R (A _ *ᵥ _) (A _ *ᵥ _) at h2
  simp only [A_pt, mul_zero, sub_zero, add_zero, c, s] at h2
  obtain ⟨φ, l, l0, e', c', s'⟩ := to_axis (x' - x) r
  have h3 := a.same (gz h φ) _ _ h2
  change R (Z _ *ᵥ _) (Z _ *ᵥ _) at h3
  simp only [Z_pt, mul_zero, sub_zero, add_zero, c', s'] at h3
  constructor
  · intro same
    rw [same, sub_self] at h3
    exact same_time a l h3
  · by_contra far
    have far : (t' - t) ^ 2 < ε * l ^ 2 := by rw [e', e, ← add_assoc]; exact not_le.mp far
    obtain ⟨u, hu⟩ := same_for_some l0 far h
    have h4 := a.same (gb h u) _ _ h3
    change R (B _ _ *ᵥ _) (B _ _ *ᵥ _) at h4
    simp only [B_pt, mul_zero, add_zero, hu] at h4
    exact same_time a _ h4

/-! ## What can -/

/-- Later, and near enough for light. The first condition says that both
    are places in space and time. -/
def before (ε : ℝ) (p q : Fin 5 → ℝ) : Prop :=
  p 4 = q 4 ∧ p 0 < q 0 ∧ ε * ((q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 + (q 3 - p 3) ^ 2) ≤ (q 0 - p 0) ^ 2

theorem before_trans (h : 0 ≤ ε) {p q r : Fin 5 → ℝ} (a : before ε p q) (b : before ε q r) :
    before ε p r := by
  obtain ⟨a4, a0, a⟩ := a
  obtain ⟨b4, b0, b⟩ := b
  refine ⟨a4.trans b4, a0.trans b0, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q 0 - p 0 := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t', t' = r 0 - q 0 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = q 1 - p 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = q 2 - p 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = q 3 - p 3 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = r 1 - q 1 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = r 2 - q 2 := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = r 3 - q 3 := ⟨_, rfl⟩
  rw [← ht, ← hx, ← hy, ← hw] at a
  rw [← ht', ← hx', ← hy', ← hw'] at b
  rw [show r 0 - p 0 = t + t' by rw [ht, ht']; ring, show r 1 - p 1 = x + x' by rw [hx, hx']; ring,
    show r 2 - p 2 = y + y' by rw [hy, hy']; ring, show r 3 - p 3 = w + w' by rw [hw, hw']; ring]
  have t0 : 0 < t := by rw [ht]; linarith
  have t0' : 0 < t' := by rw [ht']; linarith
  have cross : ε * (x * x' + y * y' + w * w') ≤ t * t' := by
    refine le_of_sq_le_sq ?_ (mul_pos t0 t0').le
    have cs : (x * x' + y * y' + w * w') ^ 2 ≤ (x ^ 2 + y ^ 2 + w ^ 2) * (x' ^ 2 + y' ^ 2 + w' ^ 2) := by
      nlinarith [sq_nonneg (x * y' - y * x'), sq_nonneg (x * w' - w * x'), sq_nonneg (y * w' - w * y')]
    calc (ε * (x * x' + y * y' + w * w')) ^ 2 = ε ^ 2 * (x * x' + y * y' + w * w') ^ 2 := by ring
      _ ≤ ε ^ 2 * ((x ^ 2 + y ^ 2 + w ^ 2) * (x' ^ 2 + y' ^ 2 + w' ^ 2)) :=
        mul_le_mul_of_nonneg_left cs (sq_nonneg ε)
      _ = (ε * (x ^ 2 + y ^ 2 + w ^ 2)) * (ε * (x' ^ 2 + y' ^ 2 + w' ^ 2)) := by ring
      _ ≤ t ^ 2 * t' ^ 2 := mul_le_mul a b (by positivity) (sq_nonneg t)
      _ = (t * t') ^ 2 := by ring
  nlinarith

/-- Entry by entry, for a vector that need not be a place. -/
macro "rows" : tactic =>
  `(tactic| simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, S, Z, A, B])

theorem keep_S (t x y w : ℝ) {p q : Fin 5 → ℝ} (o : before ε p q) :
    before ε (S t x y w *ᵥ p) (S t x y w *ᵥ q) := by
  obtain ⟨o4, o0, o⟩ := o
  have r0 : ∀ v : Fin 5 → ℝ, (S t x y w *ᵥ v) 0 = v 0 + t * v 4 := fun v => by rows
  have r1 : ∀ v : Fin 5 → ℝ, (S t x y w *ᵥ v) 1 = v 1 + x * v 4 := fun v => by rows
  have r2 : ∀ v : Fin 5 → ℝ, (S t x y w *ᵥ v) 2 = v 2 + y * v 4 := fun v => by rows
  have r3 : ∀ v : Fin 5 → ℝ, (S t x y w *ᵥ v) 3 = v 3 + w * v 4 := fun v => by rows
  have r4 : ∀ v : Fin 5 → ℝ, (S t x y w *ᵥ v) 4 = v 4 := fun v => by rows
  refine ⟨by rw [r4, r4, o4], by rw [r0, r0, o4]; linarith, ?_⟩
  rw [r0, r0, r1, r1, r2, r2, r3, r3, o4]
  simpa only [add_sub_add_right_eq_sub] using o

theorem keep_Z (θ : ℝ) {p q : Fin 5 → ℝ} (o : before ε p q) : before ε (Z θ *ᵥ p) (Z θ *ᵥ q) := by
  obtain ⟨o4, o0, o⟩ := o
  have r0 : ∀ v : Fin 5 → ℝ, (Z θ *ᵥ v) 0 = v 0 := fun v => by rows
  have r1 : ∀ v : Fin 5 → ℝ, (Z θ *ᵥ v) 1 = Real.cos θ * v 1 - Real.sin θ * v 2 := fun v => by rows; ring
  have r2 : ∀ v : Fin 5 → ℝ, (Z θ *ᵥ v) 2 = Real.sin θ * v 1 + Real.cos θ * v 2 := fun v => by rows
  have r3 : ∀ v : Fin 5 → ℝ, (Z θ *ᵥ v) 3 = v 3 := fun v => by rows
  have r4 : ∀ v : Fin 5 → ℝ, (Z θ *ᵥ v) 4 = v 4 := fun v => by rows
  refine ⟨by rw [r4, r4, o4], by rw [r0, r0]; exact o0, ?_⟩
  rw [r0, r0, r1, r1, r2, r2, r3, r3]
  refine (le_of_eq ?_).trans o
  linear_combination ε * ((q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) * Real.sin_sq_add_cos_sq θ

theorem keep_A (θ : ℝ) {p q : Fin 5 → ℝ} (o : before ε p q) : before ε (A θ *ᵥ p) (A θ *ᵥ q) := by
  obtain ⟨o4, o0, o⟩ := o
  have r0 : ∀ v : Fin 5 → ℝ, (A θ *ᵥ v) 0 = v 0 := fun v => by rows
  have r1 : ∀ v : Fin 5 → ℝ, (A θ *ᵥ v) 1 = v 1 := fun v => by rows
  have r2 : ∀ v : Fin 5 → ℝ, (A θ *ᵥ v) 2 = Real.cos θ * v 2 - Real.sin θ * v 3 := fun v => by rows; ring
  have r3 : ∀ v : Fin 5 → ℝ, (A θ *ᵥ v) 3 = Real.sin θ * v 2 + Real.cos θ * v 3 := fun v => by rows
  have r4 : ∀ v : Fin 5 → ℝ, (A θ *ᵥ v) 4 = v 4 := fun v => by rows
  refine ⟨by rw [r4, r4, o4], by rw [r0, r0]; exact o0, ?_⟩
  rw [r0, r0, r1, r1, r2, r2, r3, r3]
  refine (le_of_eq ?_).trans o
  linear_combination ε * ((q 2 - p 2) ^ 2 + (q 3 - p 3) ^ 2) * Real.sin_sq_add_cos_sq θ

theorem keep_B (h : 0 ≤ ε) (u : ℝ) {p q : Fin 5 → ℝ} (o : before ε p q) :
    before ε (B ε u *ᵥ p) (B ε u *ᵥ q) := by
  obtain ⟨o4, o0, o⟩ := o
  have r0 : ∀ v : Fin 5 → ℝ, (B ε u *ᵥ v) 0 = √(1 + ε * u ^ 2) * v 0 + ε * u * v 1 := fun v => by rows
  have r1 : ∀ v : Fin 5 → ℝ, (B ε u *ᵥ v) 1 = u * v 0 + √(1 + ε * u ^ 2) * v 1 := fun v => by rows
  have r2 : ∀ v : Fin 5 → ℝ, (B ε u *ᵥ v) 2 = v 2 := fun v => by rows
  have r3 : ∀ v : Fin 5 → ℝ, (B ε u *ᵥ v) 3 = v 3 := fun v => by rows
  have r4 : ∀ v : Fin 5 → ℝ, (B ε u *ᵥ v) 4 = v 4 := fun v => by rows
  have g0 : 0 < 1 + ε * u ^ 2 := by positivity
  have gg := Real.sq_sqrt g0.le
  have gp := Real.sqrt_pos.mpr g0
  set g := √(1 + ε * u ^ 2)
  have t0 : 0 < q 0 - p 0 := by linarith
  have small : |ε * u * (q 1 - p 1)| < g * (q 0 - p 0) := by
    refine abs_lt_of_sq_lt_sq ?_ (mul_pos gp t0).le
    have e1 : ε * (q 1 - p 1) ^ 2 ≤ (q 0 - p 0) ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ h) o
      nlinarith [sq_nonneg (q 2 - p 2), sq_nonneg (q 3 - p 3)]
    have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg h (sq_nonneg u))
    nlinarith [sq_pos_of_pos t0]
  refine ⟨by rw [r4, r4, o4], ?_, ?_⟩
  · rw [r0, r0]
    have := (abs_lt.mp small).1
    linarith
  · rw [r0, r0, r1, r1, r2, r2, r3, r3]
    have : (g * q 0 + ε * u * q 1 - (g * p 0 + ε * u * p 1)) ^ 2 -
        ε * (u * q 0 + g * q 1 - (u * p 0 + g * p 1)) ^ 2 = (q 0 - p 0) ^ 2 - ε * (q 1 - p 1) ^ 2 := by
      linear_combination ((q 0 - p 0) ^ 2 - ε * (q 1 - p 1) ^ 2) * gg
    linarith

/-- The moves that keep the order, in both directions. -/
def keeps (h : 0 ≤ ε) : Subgroup (Sym h) where
  carrier := {g | ∀ p q, before ε p q ↔ before ε ((g : Moves).val *ᵥ p) ((g : Moves).val *ᵥ q)}
  one_mem' := fun p q => by
    show _ ↔ before ε ((1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ p) ((1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ q)
    rw [one_mulVec, one_mulVec]
  mul_mem' := fun {g g'} hg hg' p q => by
    show _ ↔ before ε (((g : Moves).val * (g' : Moves).val) *ᵥ p) (((g : Moves).val * (g' : Moves).val) *ᵥ q)
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (hg' p q).trans (hg _ _)
  inv_mem' := fun {g} hg p q => by
    have e : ∀ v, (g : Moves).val *ᵥ ((g⁻¹ : Sym h) : Moves).val *ᵥ v = v := fun v => by
      rw [mulVec_mulVec]
      show ((g : Moves).val * (g : Moves).inv) *ᵥ v = v
      rw [Units.val_inv, one_mulVec]
    have := hg (((g⁻¹ : Sym h) : Moves).val *ᵥ p) (((g⁻¹ : Sym h) : Moves).val *ᵥ q)
    rw [e, e] at this
    exact this.symm

theorem both {g : Sym h} (h1 : ∀ p q, before ε p q → before ε ((g : Moves).val *ᵥ p) ((g : Moves).val *ᵥ q))
    (h2 : ∀ p q, before ε p q → before ε ((g : Moves).inv *ᵥ p) ((g : Moves).inv *ᵥ q)) : g ∈ keeps h :=
  fun p q => ⟨h1 p q, fun o => by
    have := h2 _ _ o
    rwa [mulVec_mulVec, mulVec_mulVec, Units.inv_val, one_mulVec, one_mulVec] at this⟩

/-- **All observers agree on it.** -/
theorem agreed (h : 0 ≤ ε) : Agreed h (before ε) where
  same := fun g p q o => (all_of (N := keeps h)
    (fun _ _ _ _ => both (fun _ _ => keep_S _ _ _ _) fun _ _ => keep_S _ _ _ _)
    (fun _ => both (fun _ _ => keep_Z _) fun _ _ => keep_Z _)
    (fun _ => both (fun _ _ => keep_A _) fun _ _ => keep_A _)
    (fun _ => both (fun _ _ => keep_B h _) fun _ _ => keep_B h _) g p q).mp o
  one_way := fun _ _ o o' => lt_asymm o.2.1 o'.2.1

/-- **Which events can be put in order.** Some rule on which all observers
    agree puts two events in order exactly when they are at different times
    and something no faster than light can go from one to the other. The
    rule can be chosen so that "before" is transitive. -/
theorem order_iff (h : 0 ≤ ε) (t x y w t' x' y' w' : ℝ) :
    (∃ R, Agreed h R ∧ (∀ p q r, R p q → R q r → R p r) ∧
      (R (pt t x y w) (pt t' x' y' w') ∨ R (pt t' x' y' w') (pt t x y w))) ↔
    t' ≠ t ∧ ε * ((x' - x) ^ 2 + (y' - y) ^ 2 + (w' - w) ^ 2) ≤ (t' - t) ^ 2 := by
  constructor
  · rintro ⟨R, a, _, o | o⟩
    · exact cone a o
    · obtain ⟨ne, le⟩ := cone a o
      refine ⟨ne.symm, ?_⟩
      convert le using 1 <;> ring
  · rintro ⟨ne, le⟩
    refine ⟨before ε, agreed h, fun _ _ _ => before_trans h, ?_⟩
    rcases lt_or_gt_of_ne ne with lt | lt
    · refine Or.inr ⟨rfl, lt, ?_⟩
      show ε * ((x - x') ^ 2 + (y - y') ^ 2 + (w - w') ^ 2) ≤ (t - t') ^ 2
      convert le using 1 <;> ring
    · exact Or.inl ⟨rfl, lt, le⟩

/-- **All events at different times can be put in order exactly when the
    speed of light is infinite.** -/
theorem all_iff (h : 0 ≤ ε) : (∃ R, Agreed h R ∧ ∀ t x y w t' x' y' w' : ℝ, t ≠ t' →
    (R (pt t x y w) (pt t' x' y' w') ∨ R (pt t' x' y' w') (pt t x y w))) ↔ ε = 0 := by
  constructor
  · rintro ⟨R, a, all⟩
    by_contra ne
    have pos := lt_of_le_of_ne h (Ne.symm ne)
    have far : ∀ x, x ^ 2 = (1 + 1 / ε) ^ 2 → ¬ ε * x ^ 2 ≤ 1 := fun x hx le => by
      rw [hx] at le
      have : ε * (1 + 1 / ε) ^ 2 = ε + 2 + 1 / ε := by field_simp; ring
      rw [this] at le
      have := one_div_pos.mpr pos
      linarith
    rcases all 0 0 0 0 1 (1 + 1 / ε) 0 0 zero_ne_one with o | o
    · exact far (1 + 1 / ε) rfl (by simpa using (cone a o).2)
    · exact far (-(1 + 1 / ε)) (by ring) (by simpa [sub_eq_add_neg] using (cone a o).2)
  · rintro rfl
    refine ⟨before 0, agreed h, fun t x y w t' x' y' w' ne => ?_⟩
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact Or.inl ⟨rfl, lt, by rw [zero_mul]; exact sq_nonneg _⟩
    · exact Or.inr ⟨rfl, lt, by rw [zero_mul]; exact sq_nonneg _⟩

#print axioms same_time
#print axioms to_axis
#print axioms same_for_some
#print axioms cone
#print axioms before_trans
#print axioms agreed
#print axioms order_iff
#print axioms all_iff
end Cone
