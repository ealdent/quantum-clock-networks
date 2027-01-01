import Both
import Filled

/- A universe that contains only the clocks and the pair. The energy of the
   pair alone is enough to make it expand, and time can still pass for the
   pair. -/
namespace Alone
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Cosmos Swing
open Expand hiding P
open Load (dot carry)
open Both (R load)
open One (Pair wave)
open Light hiding ray

variable (k m : ℝ) (χ : Fin 2 → ℂ)

/-- The size of the state. -/
noncomputable def N : ℂ := star (χ 0) * χ 0 + star (χ 1) * χ 1

theorem det' (x : Place) : star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := by
  simpa using congrArg star x.det

/-- The two states at rest overlap fully. -/
theorem meet : dot bar (down χ) (up χ) = num (N χ) ∧ dot bar (up χ) (down χ) = num (N χ) := by
  constructor <;> refine look_ext fun x => ?_ <;>
    simp only [dot, N, down, up, Fin.sum_univ_two, map_mul, map_add, map_sub, look_bar, look_u, look_w, look_num, star_star]
  · linear_combination (star (χ 0) * χ 0 + star (χ 1) * χ 1) * det' x
  · linear_combination (star (χ 0) * χ 0 + star (χ 1) * χ 1) * x.det

/-- Both parts together have the direction of the time of the universe. The
    spin drops out. -/
theorem spinless (i : Fin 4) : dot bar (down χ) (R Fun i *ᵥ down χ) + dot bar (up χ) (Both.P Fun i *ᵥ up χ) = 2 * num (N χ) * T i := by
  obtain ⟨r0, r1, r2, r3⟩ := rev_entries (Pi.single i 1)
  refine look_ext fun x => ?_
  simp only [dot, N, R, Both.P, Matrix.mulVec, dotProduct, Matrix.map_apply, num_eq, r0, r1, r2, r3, T, now, X, down, up, Fin.sum_univ_two, map_mul,
    map_add, map_sub, map_ofNat, look_bar, look_u, look_w, look_num, star_star]
  ring

/-- A state of the pair at rest: the amplitudes f and g of the two parts. -/
noncomputable def rest (f g : Fun) : Pair → Fun := Sum.elim (fun a => f * down χ a) fun a => g * up χ a

variable {k m χ}

theorem real_N : bar (num (N χ) : Fun) = num (N χ) := look_ext fun x => by
  rw [look_bar, look_num]; simp only [N, star_add, star_mul', star_star]; ring

theorem both (φ ψ : Fin 2 → Fun) (M M' : Matrix (Fin 2) (Fin 2) Fun) :
    dot bar φ ((M + M') *ᵥ ψ) = dot bar φ (M *ᵥ ψ) + dot bar φ (M' *ᵥ ψ) := by
  simp only [dot, Matrix.add_mulVec, Pi.add_apply, mul_add, sum_add_distrib]
theorem scaled (φ ψ : Fin 2 → Fun) (c : Fun) : dot bar φ ((c • (1 : Matrix (Fin 2) (Fin 2) Fun)) *ᵥ ψ) = c * dot bar φ ψ := by
  simp only [dot, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun x _ => by ring

/-- **What a pair at rest weighs.** If its amplitudes change with the time of
    the universe alone, all of its energy and momentum is a density of energy
    at rest. -/
theorem weigh {f g c : Fun} (hf : ∀ i, p k m i f = T i * (c * f + num m * g)) (hg : ∀ i, p k m i g = T i * (c * g - num m * f))
    (hc : bar c = c) (a b : Fin 4) : load bar (p k m) 1 1 (rest χ f g) a b =
      num (Complex.I * m) * (bar f * g - f * bar g) * num (N χ) * (T a * T b) := by
  have e1 : ∀ i j, carry bar (p k m) (R Fun) (Both.one (rest χ f g)) i j =
      num (1 / 2) * H * (bar f * f) * dot bar (down χ) ((R Fun i * Both.P Fun j) *ᵥ up χ) +
        bar f * (c * f + num m * g - num (1 / 2) * H * f) * (T j * dot bar (down χ) (R Fun i *ᵥ down χ)) := fun i j => by
    have h : ∀ y, p k m j (Both.one (rest χ f g) y) = num (1 / 2) * H * f * (Both.P Fun j *ᵥ up χ) y +
        (c * f + num m * g - num (1 / 2) * H * f) * T j * down χ y := fun y => by
      show p k m j (f * down χ y) = _
      rw [Derivation.leibniz, hf, show p k m j (down χ y) = _ from P_down k m χ _ y]
      simp only [Both.P, Matrix.mulVec, dotProduct, Matrix.map_apply, num_eq, Fin.sum_univ_two, smul_eq_mul, T]; ring
    rw [← Matrix.mulVec_mulVec]
    simp only [carry, h]
    simp only [dot, Both.one, rest, Sum.elim_inl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_mul]; ring
  have e2 : ∀ i j, carry bar (p k m) (Both.P Fun) (Both.two (rest χ f g)) i j =
      num (1 / 2) * H * (bar g * g) * dot bar (up χ) ((Both.P Fun i * R Fun j) *ᵥ down χ) +
        bar g * (c * g - num m * f - num (1 / 2) * H * g) * (T j * dot bar (up χ) (Both.P Fun i *ᵥ up χ)) := fun i j => by
    have h : ∀ y, p k m j (Both.two (rest χ f g) y) = num (1 / 2) * H * g * (R Fun j *ᵥ down χ) y +
        (c * g - num m * f - num (1 / 2) * H * g) * T j * up χ y := fun y => by
      show p k m j (g * up χ y) = _
      rw [Derivation.leibniz, hg, show p k m j (up χ y) = _ from P_up k m χ _ y]
      simp only [Both.R, Matrix.mulVec, dotProduct, Matrix.map_apply, num_eq, Fin.sum_univ_two, smul_eq_mul, T]; ring
    rw [← Matrix.mulVec_mulVec]
    simp only [carry, h]
    simp only [dot, Both.two, rest, Sum.elim_inr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_mul]; ring
  have x1 : ∀ i j, dot bar (down χ) ((R Fun i * Both.P Fun j) *ᵥ up χ) + dot bar (down χ) ((R Fun j * Both.P Fun i) *ᵥ up χ) =
      2 * Pull.g Fun i j * num (N χ) := fun i j => by rw [← both, Both.st, ← (meet χ).1]; exact scaled _ _ _
  have x2 : ∀ i j, dot bar (up χ) ((Both.P Fun i * R Fun j) *ᵥ down χ) + dot bar (up χ) ((Both.P Fun j * R Fun i) *ᵥ down χ) =
      2 * Pull.g Fun i j * num (N χ) := fun i j => by rw [← both, Both.ts, ← (meet χ).2]; exact scaled _ _ _
  have y1 : ∀ i, bar (dot bar (down χ) (R Fun i *ᵥ down χ)) = dot bar (down χ) (R Fun i *ᵥ down χ) := fun i =>
    Load.dot_her (conjugate k m) (Both.R_her (conjugate k m) i) _ _
  have y2 : ∀ i, bar (dot bar (up χ) (Both.P Fun i *ᵥ up χ)) = dot bar (up χ) (Both.P Fun i *ᵥ up χ) := fun i =>
    Load.dot_her (conjugate k m) (Both.P_her (conjugate k m) i) _ _
  have rg : bar (Pull.g Fun a b) = Pull.g Fun a b := real_D a b
  have rb : ∀ f : Fun, bar (bar f) = f := (conjugate k m).back
  have s1 : carry bar (p k m) (R Fun) (Both.one (rest χ f g)) b a + carry bar (p k m) (R Fun) (Both.one (rest χ f g)) a b =
      num (1 / 2) * H * (bar f * f) * (2 * Pull.g Fun a b * num (N χ)) + bar f * (c * f + num m * g - num (1 / 2) * H * f) *
        (T a * dot bar (down χ) (R Fun b *ᵥ down χ) + T b * dot bar (down χ) (R Fun a *ᵥ down χ)) := by
    rw [e1, e1]; linear_combination num (1 / 2) * H * (bar f * f) * x1 a b
  have s2 : carry bar (p k m) (Both.P Fun) (Both.two (rest χ f g)) b a + carry bar (p k m) (Both.P Fun) (Both.two (rest χ f g)) a b =
      num (1 / 2) * H * (bar g * g) * (2 * Pull.g Fun a b * num (N χ)) + bar g * (c * g - num m * f - num (1 / 2) * H * g) *
        (T a * dot bar (up χ) (Both.P Fun b *ᵥ up χ) + T b * dot bar (up χ) (Both.P Fun a *ᵥ up χ)) := by
    rw [e2, e2]; linear_combination num (1 / 2) * H * (bar g * g) * x2 a b
  have h2 : bar (num (1 / 2) : Fun) = num (1 / 2) := by have := real_num (1 / 2); push_cast at this; exact this
  have c1 := congrArg bar s1
  have c2 := congrArg bar s2
  simp only [map_add, map_sub, map_mul, map_ofNat, y1, y2, rg, rb, hc, real_num, real_T, real_H, real_N, h2] at c1 c2
  have q4 : num (Complex.I * m) = 4 * (num (Complex.I / 4) * num (m : ℂ) : Fun) := look_ext fun x => by
    simp only [map_mul, look_num, map_ofNat]; ring
  have a1 : algebraMap ℂ Fun (1 : ℝ) = 1 := by rw [Complex.ofReal_one, map_one]
  unfold load Both.twice
  rw [q4, a1, num_eq]
  linear_combination num (Complex.I / 4) * (s1 - c1 + s2 - c2 + num m * (bar f * g - f * bar g) * (T a * spinless χ b + T b * spinless χ a))

/-! ## The universe with the pair alone -/

/-- The two amplitudes. The numbers z 6 and z 7 are the coordinates of the
    hand of a clock that turns at the rate m. -/
noncomputable def F (A B : ℝ) : Fun := H * (num A * z 6 + num (Complex.I * B) * z 7)
noncomputable def G (A B : ℝ) : Fun := H * (num A * z 7 - num (Complex.I * B) * z 6)
/-- The square of the length of the hand. -/
noncomputable def hand : Fun := z 6 * z 6 + z 7 * z 7

variable (k m χ) (A B : ℝ)

theorem P_F (v : Fin 4 → ℝ) : Expand.P k m v (F A B) = now (X v) * (-(num k * H) * F A B + num m * G A B) := by
  have h1 : Expand.P k m v (z 1) = -(num k * (H * H) * now (X v)) := P_z k m _ 1
  have h6 : Expand.P k m v (z 6) = num m * now (X v) * z 7 := P_z k m _ 6
  have h7 : Expand.P k m v (z 7) = -(num m * now (X v) * z 6) := P_z k m _ 7
  unfold F G
  simp only [Derivation.leibniz, map_add, D_num, h1, h6, h7, smul_eq_mul, mul_zero, add_zero]; ring
theorem P_G (v : Fin 4 → ℝ) : Expand.P k m v (G A B) = now (X v) * (-(num k * H) * G A B - num m * F A B) := by
  have h1 : Expand.P k m v (z 1) = -(num k * (H * H) * now (X v)) := P_z k m _ 1
  have h6 : Expand.P k m v (z 6) = num m * now (X v) * z 7 := P_z k m _ 6
  have h7 : Expand.P k m v (z 7) = -(num m * now (X v) * z 6) := P_z k m _ 7
  unfold F G
  simp only [Derivation.leibniz, map_sub, D_num, h1, h6, h7, smul_eq_mul, mul_zero, add_zero]; ring

/-- **The pair obeys its seven constraints in a universe filled with dust.** -/
theorem seven : (∀ i j s, One.idle l i j (rest χ (F A B) (G A B)) s = 0) ∧
    ∀ s, wave (p (3 / 2) m) One.D (One.numbers m (-m)) (rest χ (F A B) (G A B)) s = 0 := by
  have hf : ∀ i a, p (3 / 2) m i (rest χ (F A B) (G A B) (.inl a)) = num (1 / 2) * H * F A B * (num (pauli (Pi.single i 1) a 0) * up χ 0 +
      num (pauli (Pi.single i 1) a 1) * up χ 1) + (num m * G A B - num 2 * H * F A B) * (T i * down χ a) := fun i a => by
    show p (3 / 2) m i (F A B * down χ a) = _
    rw [Derivation.leibniz, show p (3 / 2) m i (F A B) = _ from P_F _ m A B _, show p (3 / 2) m i (down χ a) = _ from P_down _ m χ _ a]
    refine look_ext fun x => ?_
    simp only [smul_eq_mul, map_add, map_sub, map_neg, map_mul, look_num, T]; push_cast; ring
  have hg : ∀ i a, p (3 / 2) m i (rest χ (F A B) (G A B) (.inr a)) = num (1 / 2) * H * G A B * (num (rev (Pi.single i 1) a 0) * down χ 0 +
      num (rev (Pi.single i 1) a 1) * down χ 1) + (-(num m * F A B) - num 2 * H * G A B) * (T i * up χ a) := fun i a => by
    show p (3 / 2) m i (G A B * up χ a) = _
    rw [Derivation.leibniz, show p (3 / 2) m i (G A B) = _ from P_G _ m A B _, show p (3 / 2) m i (up χ a) = _ from P_up _ m χ _ a]
    refine look_ext fun x => ?_
    simp only [smul_eq_mul, map_add, map_sub, map_neg, map_mul, look_num, T]; push_cast; ring
  refine ⟨fun i j s => ?_, ?_⟩
  · refine idle_of χ (fun h => ?_) (fun h => ?_) i j s <;>
      simp only [F, G, Derivation.leibniz, map_add, map_sub, D_num, L_z, smul_zero, add_zero, sub_zero]
  · refine join _ m (fun a => ((collect hf hg a).1).trans ?_) fun a => ((collect hf hg a).2).trans ?_ <;>
      refine look_ext fun x => ?_ <;>
      simp only [rest, Sum.elim_inl, Sum.elim_inr, map_mul, map_add, map_sub, map_neg, look_num, map_ofNat] <;> ring

/-- **The energy of the pair.** It is positive exactly if A and B have the same
    sign. -/
theorem energy (a b : Fin 4) : load bar (p k m) 1 1 (rest χ (F A B) (G A B)) a b =
    num (2 * m * A * B : ℝ) * num (N χ) * hand * (H * H) * (T a * T b) := by
  rw [weigh (c := -(num k * H)) (fun i => P_F k m A B _) (fun i => P_G k m A B _) (by rw [map_neg, map_mul, real_num, real_H])]
  refine look_ext fun x => ?_
  simp only [F, G, hand, map_mul, map_add, map_sub, look_bar, look_num, look_z, star_mul', star_real,
    show star Complex.I = -Complex.I from Complex.conj_I]
  push_cast
  linear_combination (-2 * (x.z 1 : ℂ) ^ 2 * m * A * B * (x.z 6 ^ 2 + x.z 7 ^ 2) * N χ * look x (T a) * look x (T b)) * Complex.I_sq

/-- Einstein's numbers of a universe filled with dust. -/
theorem dust (a b : Fin 4) : einstein signs (r (3 / 2)) a b = -(num 3 * (H * H) * (T a * T b)) := by
  have e : ∀ i, sg Fun signs i * D i i = 1 := fun i => by rw [D_eq, if_pos rfl, Cosmos.sq]
  have tot : total signs (r (3 / 2)) = num 3 * (H * H) := by
    unfold total
    have h : ∀ j, sg Fun signs j * ricci signs (r (3 / 2)) j j = num (3 - 3 / 2 : ℝ) * (H * H) * (sg Fun signs j * D j j) -
        num (2 * (3 / 2) : ℝ) * (H * H) * (sg Fun signs j * (T j * T j)) := fun j => by rw [Filled.ricci_is]; ring
    simp only [h, sum_sub_distrib, ← mul_sum, e, Filled.T_T, sum_const, card_univ, Fintype.card_fin]
    refine look_ext fun x => ?_
    simp only [map_sub, map_mul, map_one, map_ofNat, look_num, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast; ring
  unfold einstein
  rw [tot, Filled.ricci_is]
  refine look_ext fun x => ?_
  show look x (_ - _ * D a b) = _
  simp only [map_sub, map_mul, map_neg, look_num, num_eq]
  push_cast; ring

/-- The size of the state as a real number. -/
noncomputable def amount : ℝ := Complex.normSq (χ 0) + Complex.normSq (χ 1)
theorem N_amount : N χ = (amount χ : ℂ) := by
  unfold N amount; push_cast; rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; rfl

/-- **The pair alone makes the universe expand.** With no other matter,
    Einstein's equations hold at a reading exactly if the state has one
    definite strength there. The number κ stands for 8πG. -/
theorem alone (κ : ℝ) (x : Place) :
    (∀ a b, look x (einstein signs (r (3 / 2)) a b) = -(κ * look x (load bar (p (3 / 2) m) 1 1 (rest χ (F A B) (G A B)) a b))) ↔
      κ * (2 * m * (A * B)) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) = 3 := by
  have v : ∀ a b, look x (load bar (p (3 / 2) m) 1 1 (rest χ (F A B) (G A B)) a b) =
      ((2 * m * (A * B) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) : ℝ) : ℂ) * (x.z 1 * x.z 1) * (look x (T a) * look x (T b)) := fun a b => by
    rw [energy, N_amount]; simp only [hand, map_mul, map_add, look_num, look_z]; push_cast; ring
  have w : ∀ a b, look x (einstein signs (r (3 / 2)) a b) = -(3 * (x.z 1 * x.z 1 : ℂ) * (look x (T a) * look x (T b))) := fun a b => by
    rw [dust]; simp only [map_neg, map_mul, look_num, look_z]
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, look x (T a) ≠ 0 := by
      by_contra no
      push_neg at no
      have := congrArg (look x) Filled.T_T
      simp [map_sum, no] at this
    have e := h a a
    rw [v, w] at e
    have z1 : (x.z 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (growing x).ne'
    have n : ((x.z 1 * x.z 1 : ℂ) * (look x (T a) * look x (T a))) ≠ 0 := mul_ne_zero (mul_ne_zero z1 z1) (mul_ne_zero ha ha)
    have q : ((κ * (2 * m * (A * B)) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by
      refine mul_right_cancel₀ n ?_
      push_cast at e ⊢
      linear_combination e
    exact_mod_cast q
  · intro h a b
    have q : ((κ * (2 * m * (A * B)) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by rw [h]
    rw [v, w]
    push_cast at q ⊢
    linear_combination (x.z 1 * x.z 1 * (look x (T a) * look x (T b)) : ℂ) * q

/-- That strength is the same at all readings that shifts connect. So the
    equations hold in the whole universe if they hold at one reading. -/
theorem everywhere : (∀ v, Expand.P k m v hand = 0) ∧ ∀ h, L h hand = 0 := by
  constructor
  · intro v
    have h6 : Expand.P k m v (z 6) = num m * now (X v) * z 7 := P_z k m _ 6
    have h7 : Expand.P k m v (z 7) = -(num m * now (X v) * z 6) := P_z k m _ 7
    simp only [hand, Derivation.leibniz, map_add, h6, h7, smul_eq_mul]; ring
  · intro h; simp only [hand, Derivation.leibniz, map_add, L_z, smul_zero, add_zero]

/-- **Time passes for the pair, unless its energy is as large as it can be.**
    Along every direction slower than light the state changes by more than a
    common factor, exactly if A² and B² differ. -/
theorem passes (hm : m ≠ 0) {v : Fin 4 → ℝ} (hv : 0 < form v v) (x : Place) (hx : x.z 6 ^ 2 + x.z 7 ^ 2 ≠ 0) :
    look x (F A B * Expand.P k m v (G A B) - G A B * Expand.P k m v (F A B)) ≠ 0 ↔ A ^ 2 ≠ B ^ 2 := by
  have e : look x (F A B * Expand.P k m v (G A B) - G A B * Expand.P k m v (F A B)) =
      -(m * look x (now (X v)) * (x.z 1 * x.z 1) * ((x.z 6 ^ 2 + x.z 7 ^ 2 : ℝ) : ℂ)) * ((A ^ 2 - B ^ 2 : ℝ) : ℂ) := by
    rw [P_F, P_G]
    simp only [F, G, map_mul, map_add, map_sub, map_neg, look_num, look_z]
    push_cast
    linear_combination (-(m : ℂ) * look x (now (X v)) * (x.z 1 * x.z 1) * B ^ 2 * (x.z 6 ^ 2 + x.z 7 ^ 2)) * Complex.I_sq
  have z1 : (x.z 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (growing x).ne'
  have n : -(m * look x (now (X v)) * (x.z 1 * x.z 1) * ((x.z 6 ^ 2 + x.z 7 ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hm) (leads hv x)) (mul_ne_zero z1 z1))
      (Complex.ofReal_ne_zero.mpr hx))
  rw [e, mul_ne_zero_iff_left n, Complex.ofReal_ne_zero, sub_ne_zero]

/-- **Energy against change.** The square of the mass times the weight of both
    parts is the square of the energy plus a term that vanishes exactly if
    nothing changes. -/
theorem most : (num m * ∑ i, sg Fun signs i * (T i * (Flow.first bar (rest χ (F A B) (G A B)) i + Flow.second bar (rest χ (F A B) (G A B)) i))) ^ 2 =
    (num (2 * m * A * B : ℝ) * num (N χ) * hand * (H * H)) ^ 2 + (num (m * (A ^ 2 - B ^ 2) : ℝ) * num (N χ) * hand * (H * H)) ^ 2 := by
  have e := amounts χ (F A B) (G A B)
  have s : ∑ i, sg Fun signs i * (T i * (Flow.first bar (rest χ (F A B) (G A B)) i + Flow.second bar (rest χ (F A B) (G A B)) i)) =
      (bar (F A B) * F A B + bar (G A B) * G A B) * num (N χ) := by
    simp only [mul_add, sum_add_distrib, add_mul]; exact congrArg₂ (· + ·) e.1 e.2
  rw [s]
  refine look_ext fun x => ?_
  simp only [F, G, hand, map_pow, map_mul, map_add, map_sub, look_bar, look_num, look_z, star_mul', star_real,
    show star Complex.I = -Complex.I from Complex.conj_I]
  have i2 := Complex.I_sq
  have w : ((x.z 1 : ℂ) * (A * x.z 6 + -Complex.I * B * x.z 7) * (x.z 1 * (A * x.z 6 + Complex.I * B * x.z 7)) +
      x.z 1 * (A * x.z 7 - -Complex.I * B * x.z 6) * (x.z 1 * (A * x.z 7 - Complex.I * B * x.z 6))) =
        x.z 1 ^ 2 * (A ^ 2 + B ^ 2) * (x.z 6 ^ 2 + x.z 7 ^ 2) := by
    linear_combination (-(x.z 1 : ℂ) ^ 2 * B ^ 2 * (x.z 6 ^ 2 + x.z 7 ^ 2)) * i2
  rw [w]
  push_cast; ring

/-- **The spacetime does not show whether time passes.** Two states with the
    same product of A and B curve the spacetime in the same way. In one of them
    A and B can be equal, and nothing changes in it. -/
theorem hidden {A' B' : ℝ} (h : A * B = A' * B') (a b : Fin 4) :
    load bar (p k m) 1 1 (rest χ (F A B) (G A B)) a b = load bar (p k m) 1 1 (rest χ (F A' B') (G A' B')) a b := by
  rw [energy, energy, mul_assoc (2 * m), mul_assoc (2 * m), h]

/-- A reading. -/
noncomputable def start : Place where
  z _ := 1
  G := 1
  det := by simp
  pos _ _ := one_pos

/-- **A universe with nothing but the clocks and a pair for which time
    passes.** There is one for every mass m and every strength κ of gravity. -/
theorem lives (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ) : ∃ (A B : ℝ) (χ : Fin 2 → ℂ) (x : Place),
    (∀ a b, look x (einstein signs (r (3 / 2)) a b) = -(κ * look x (load bar (p (3 / 2) m) 1 1 (rest χ (F A B) (G A B)) a b))) ∧
      ∀ v : Fin 4 → ℝ, 0 < form v v → look x (F A B * Expand.P (3 / 2) m v (G A B) - G A B * Expand.P (3 / 2) m v (F A B)) ≠ 0 := by
  let c : ℝ := 3 / (4 * κ * m)
  have c0 : 0 < c := by positivity
  refine ⟨c + 1, c / (c + 1), ![1, 0], start, (alone m _ _ _ κ start).mpr ?_, fun v hv => (passes _ m _ _ hm.ne' hv start ?_).mpr ?_⟩
  · have : (c + 1) * (c / (c + 1)) = c := by field_simp
    rw [this]
    simp only [amount, start, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, c]
    field_simp; norm_num
  · simp [start]
  · have h : c / (c + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h0 : 0 < c / (c + 1) := by positivity
    nlinarith

/-- **Two such states cannot be added.** If gravity allows two states, it does
    not allow their sum. -/
theorem no_sum {A' B' κ : ℝ} {x : Place} (h : κ * (2 * m * (A * B)) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) = 3)
    (h' : κ * (2 * m * (A' * B')) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) = 3) :
    κ * (2 * m * ((A + A') * (B + B'))) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) ≠ 3 := by
  intro s
  let c : ℝ := κ * (2 * m) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2)
  have e : c * (A * B) = 3 := by simp only [c]; linarith
  have e' : c * (A' * B') = 3 := by simp only [c]; linarith
  have q : c * (A * B') + c * (A' * B) = -3 := by simp only [c] at e e' ⊢; linarith
  have q' : (c * (A * B')) * (c * (A' * B)) = 9 := by linear_combination (c * (A' * B')) * e + 3 * e'
  nlinarith [sq_nonneg (c * (A * B') - c * (A' * B))]

/-! ## The size of the universe -/

/-- The square root of the volume. -/
noncomputable def size : Fun := z 8 * (z 8 * z 8)
/-- The energy of the pair in a volume that grows with the universe. -/
noncomputable def held : Fun := num (2 * m * A * B : ℝ) * num (N χ) * hand * (H * H) * (size * size)

/-- **How fast the pair makes the universe grow.** The energy in the volume is
    conserved. By Einstein's equations it fixes the square of the speed at
    which the square root of the volume grows. -/
theorem speed (v : Fin 4 → ℝ) : Expand.P (3 / 2) m v size = num (3 / 2) * H * size * now (X v) ∧
    Expand.P (3 / 2) m v (held m χ A B) = 0 ∧ ∀ (κ : ℝ) (x : Place), κ * (2 * m * (A * B)) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) = 3 →
      look x (num (3 / 2) * H * size) ^ 2 = 3 / 4 * κ * look x (held m χ A B) := by
  have h1 : Expand.P (3 / 2) m v (z 1) = -(num (3 / 2 : ℝ) * (H * H) * now (X v)) := P_z _ m _ 1
  have h8 : Expand.P (3 / 2) m v (z 8) = num (1 / 2) * H * now (X v) * z 8 := P_z _ m _ 8
  have s : Expand.P (3 / 2) m v size = num (3 / 2) * H * size * now (X v) := by
    unfold size
    simp only [Derivation.leibniz, h8, smul_eq_mul]
    refine look_ext fun x => ?_
    simp only [map_mul, map_add, look_num]; ring
  refine ⟨s, ?_, fun κ x h => ?_⟩
  · unfold held
    simp only [Derivation.leibniz, D_num, h1, s, (everywhere (3 / 2) m).1 v, smul_eq_mul, mul_zero, add_zero]
    refine look_ext fun x => ?_
    simp only [map_mul, map_add, map_neg, map_zero, look_num]; push_cast; ring
  · have q : ((κ * (2 * m * (A * B)) * amount χ * (x.z 6 ^ 2 + x.z 7 ^ 2) : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by rw [h]
    rw [held, N_amount]
    simp only [size, hand, map_mul, map_add, look_num, look_z]
    push_cast at q ⊢
    linear_combination (-(3 / 4) * (x.z 1 : ℂ) ^ 2 * x.z 8 ^ 6) * q

#print axioms meet
#print axioms spinless
#print axioms weigh
#print axioms seven
#print axioms energy
#print axioms dust
#print axioms alone
#print axioms everywhere
#print axioms passes
#print axioms most
#print axioms hidden
#print axioms lives
#print axioms no_sum
#print axioms speed
end Alone
