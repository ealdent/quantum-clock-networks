import Bundle
import Timeless

/- What all sets of readings have in common: directions seen from a reading,
   the idle constraints, and the commutator of two interacting ones. -/
namespace Frame
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Bundle
open Light hiding ray

variable {n : ℕ} {K : Finset (Fin n)}

/-! ## The functions of the readings -/

/-- The numbers for the place and time. -/
noncomputable def z (i : Fin n) : Fn n K := co (.inl i)
/-- The four numbers for direction and speed. -/
noncomputable def u (a b : Fin 2) : Fn n K := co (.inr (.inl (a, b)))
/-- Their conjugates. -/
noncomputable def w (a b : Fin 2) : Fn n K := co (.inr (.inr (a, b)))
noncomputable def num (c : ℂ) : Fn n K := algebraMap ℂ (Fn n K) c

variable (x : Reading n K)
@[simp] theorem look_z (i : Fin n) : look x (z i) = x.z i := look_co x _
@[simp] theorem look_u (a b : Fin 2) : look x (u a b) = x.G a b := look_co x _
@[simp] theorem look_w (a b : Fin 2) : look x (w a b) = star (x.G a b) := look_co x _
@[simp] theorem look_num (c : ℂ) : look x (num c) = c := (look x).commutes c

theorem det_u : (u 0 0 : Fn n K) * u 1 1 - u 0 1 * u 1 0 = 1 := look_ext fun x => by simpa using x.det
theorem det_w : (w 0 0 : Fn n K) * w 1 1 - w 0 1 * w 1 0 = 1 := look_ext fun x => by
  have := congrArg star x.det
  simpa using this

/-- The matrix of a direction v, seen from the reading. -/
noncomputable def X (v : Fin 4 → ℝ) (a b : Fin 2) : Fn n K :=
  u a 0 * num (pauli v 0 0) * w b 0 + u a 0 * num (pauli v 0 1) * w b 1 +
    u a 1 * num (pauli v 1 0) * w b 0 + u a 1 * num (pauli v 1 1) * w b 1

/-- The velocities of an idle constraint. -/
noncomputable def turn (h : Skew 3) : Name n → Fn n K
  | .inl _ => 0
  | .inr (.inl (a, b)) => u a 0 * num (gen h 0 b) + u a 1 * num (gen h 1 b)
  | .inr (.inr (a, b)) => w a 0 * num (star (gen h 0 b)) + w a 1 * num (star (gen h 1 b))

theorem herm (v : Fin 4 → ℝ) (a b : Fin 2) : star (pauli v a b) = pauli v b a := (pauli_hermitian v).apply b a

theorem look_X (v : Fin 4 → ℝ) (a b : Fin 2) : star (look x (X v a b)) = look x (X v b a) := by
  simp only [X, map_add, map_mul, look_u, look_w, look_num, star_add, star_mul', herm, star_star]
  ring

theorem real_of {c : ℂ} (h : star c = c) : ∃ t : ℝ, c = t := ⟨c.re, (Complex.conj_eq_iff_re.mp h).symm⟩

theorem tangent_of {f : Name n → Fn n K} (h1 : ∀ (x : Reading n K) i, star (look x (f (.inl i))) = look x (f (.inl i)))
    (h2 : ∀ x : Reading n K, ∃ a b c : ℂ, ∀ j, look x (f (.inr (.inl (0, j)))) = a * x.G 0 j + b * x.G 1 j ∧
      look x (f (.inr (.inl (1, j)))) = c * x.G 0 j - a * x.G 1 j)
    (h3 : ∀ (x : Reading n K) a b, look x (f (.inr (.inr (a, b)))) = star (look x (f (.inr (.inl (a, b)))))) : Tangent f :=
  fun x => ⟨fun i => real_of (h1 x i), h2 x, fun a => h3 x a.1 a.2⟩

theorem pair {Q : Fin 2 → Prop} (h0 : Q 0) (h1 : Q 1) (i : Fin 2) : Q i := by
  fin_cases i <;> assumption

theorem star_real (t : ℝ) : star (t : ℂ) = t := Complex.conj_ofReal t
theorem star_one_half : star (1 / 2 : ℂ) = 1 / 2 := by simp
theorem star_I_half : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by simp; ring
theorem gen_trace (h : Skew 3) : gen h 1 1 = - gen h 0 0 := by
  show gam _ _ _ _ _ _ 1 1 = - gam _ _ _ _ _ _ 0 0
  apply Complex.ext <;> simp [gam] <;> ring

theorem turn_tangent (h : Skew 3) : Tangent (turn (n := n) (K := K) h) := by
  refine tangent_of (fun x i => by simp [turn]) (fun x => ⟨(x.G 0 0 * gen h 0 0 + x.G 0 1 * gen h 1 0) * x.G 1 1 -
      (x.G 0 0 * gen h 0 1 + x.G 0 1 * gen h 1 1) * x.G 1 0,
    (x.G 0 0 * gen h 0 1 + x.G 0 1 * gen h 1 1) * x.G 0 0 - (x.G 0 0 * gen h 0 0 + x.G 0 1 * gen h 1 0) * x.G 0 1,
    (x.G 1 0 * gen h 0 0 + x.G 1 1 * gen h 1 0) * x.G 1 1 - (x.G 1 0 * gen h 0 1 + x.G 1 1 * gen h 1 1) * x.G 1 0,
    fun j => ⟨?_, ?_⟩⟩) fun x a b => by simp [turn]
  · fin_cases j <;> simp [turn, gen_trace]
    · linear_combination -(x.G 0 0 * gen h 0 0 + x.G 0 1 * gen h 1 0) * x.det
    · linear_combination -(x.G 0 0 * gen h 0 1 - x.G 0 1 * gen h 0 0) * x.det
  · fin_cases j <;> simp [turn, gen_trace]
    · linear_combination -(x.G 1 0 * gen h 0 0 + x.G 1 1 * gen h 1 0) * x.det
    · linear_combination -(x.G 1 0 * gen h 0 1 - x.G 1 1 * gen h 0 0) * x.det

/-- The idle constraint for the motion h. -/
noncomputable def L (h : Skew 3) : Derivation ℂ (Fn n K) (Fn n K) := (turn_tangent h).make.choose
theorem L_co (h : Skew 3) (m : Name n) : L h (co (K := K) m) = turn h m := (turn_tangent h).make.choose_spec m

theorem L_z (h : Skew 3) (i : Fin n) : L h (z i : Fn n K) = 0 := L_co h _
theorem L_u (h : Skew 3) (a b : Fin 2) : L h (u a b : Fn n K) = u a 0 * num (gen h 0 b) + u a 1 * num (gen h 1 b) := L_co h _
theorem L_w (h : Skew 3) (a b : Fin 2) :
    L h (w a b : Fn n K) = w a 0 * num (star (gen h 0 b)) + w a 1 * num (star (gen h 1 b)) := L_co h _
theorem D_num (D : Derivation ℂ (Fn n K) (Fn n K)) (c : ℂ) : D (num c) = 0 := D.map_algebraMap c
theorem shift_ext {D E : Derivation ℂ (Fn n K) (Fn n K)} (hz : ∀ i, D (z i) = E (z i)) (hu : ∀ a b, D (u a b) = E (u a b))
    (hw : ∀ a b, D (w a b) = E (w a b)) : D = E := Fn.ext_der fun m => by
  rcases m with i | ⟨a, b⟩ | ⟨a, b⟩
  · exact hz i
  · exact hu a b
  · exact hw a b
theorem num_eq (c : ℂ) : algebraMap ℂ (Fn n K) c = num c := rfl

theorem z_co (i : Fin n) : (z i : Fn n K) = co (.inl i) := rfl
theorem u_co (a b : Fin 2) : (u a b : Fn n K) = co (.inr (.inl (a, b))) := rfl
theorem w_co (a b : Fin 2) : (w a b : Fn n K) = co (.inr (.inr (a, b))) := rfl

attribute [irreducible] z u w num X

/-! ## The commutators with idle constraints -/

theorem L_X (h : Skew 3) (v : Fin 4 → ℝ) (a b : Fin 2) : L h (X v a b : Fn n K) = X (h.1 v) a b := by
  have e : ∀ c d, pauli (h.1 v) c d = gen h c 0 * pauli v 0 d + gen h c 1 * pauli v 1 d +
      (pauli v c 0 * star (gen h d 0) + pauli v c 1 * star (gen h d 1)) := fun c d => by
    rw [← gen_pauli]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine look_ext fun x => ?_
  unfold X
  simp only [map_add, Derivation.leibniz, D_num, L_u, L_w, smul_eq_mul, map_mul, look_u, look_w, look_num, e, map_zero]
  ring

theorem L_L (h k : Skew 3) : com (L h) (L k) = L (n := n) (K := K) (comm h k) := by
  have e : ∀ c d, gen (comm h k) c d = gen h c 0 * gen k 0 d + gen h c 1 * gen k 1 d -
      (gen k c 0 * gen h 0 d + gen k c 1 * gen h 1 d) := fun c d => by
    rw [gen_comm]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine Fn.ext_der fun m => look_ext fun x => ?_
  rw [com_apply, L_co, L_co, L_co]
  rcases m with i | ⟨a, b⟩ | ⟨a, b⟩
  · simp [turn]
  · simp only [turn, map_add, map_sub, Derivation.leibniz, D_num, L_u, smul_eq_mul, mul_zero, zero_add, map_mul, look_u,
      look_num, e]
    ring
  · simp only [turn, map_add, map_sub, Derivation.leibniz, D_num, L_w, smul_eq_mul, mul_zero, zero_add, map_mul, look_w,
      look_num, e, star_add, star_sub, star_mul']
    ring

/-- The basis turned by the six idle constraints of the axes. -/
def tab : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ
  | 0, 1 => (!![0, -1; -1, 0], 0)
  | 0, 2 => (0, !![0, 1; -1, 0])
  | 0, 3 => (!![-1, 0; 0, 1], 0)
  | 1, 2 => (0, !![-1, 0; 0, 1])
  | 1, 3 => (!![0, 1; -1, 0], 0)
  | 2, 3 => (0, !![0, -1; -1, 0])
  | _, _ => 0

theorem gen_spin {k m : Fin 4} (h : k < m) (a b : Fin 2) :
    gen (spin k m) a b = 1 / 2 * ((tab k m).1 a b : ℂ) + Complex.I / 2 * ((tab k m).2 a b : ℂ) := by
  show gam (Table.turn (Light.sign 3) k m _ 1) (Table.turn (Light.sign 3) k m _ 2) (Table.turn (Light.sign 3) k m _ 3)
    (Table.turn (Light.sign 3) k m _ 3) (Table.turn (Light.sign 3) k m _ 1) (Table.turn (Light.sign 3) k m _ 2) a b = _
  have s0 : Light.sign 3 0 = 1 := rfl
  have s1 : Light.sign 3 1 = -1 := rfl
  have s2 : Light.sign 3 2 = -1 := rfl
  have s3 : Light.sign 3 3 = -1 := rfl
  fin_cases k <;> fin_cases m <;> first | exact absurd h (by decide) | skip
  all_goals fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [gam, tab, Table.turn, δ, s0, s1, s2, s3] <;> norm_num

theorem X_comb {v v1 v2 : Fin 4 → ℝ} {c1 c2 : ℝ} (e : v = c1 • v1 + c2 • v2) (a b : Fin 2) :
    (X v a b : Fn n K) = num c1 * X v1 a b + num c2 * X v2 a b := by
  have h : ∀ a b, pauli v a b = c1 * pauli v1 a b + c2 * pauli v2 a b := fun a b => by
    rw [e, map_add, map_smul, map_smul]
    simp
  refine look_ext fun x => ?_
  simp only [X, map_add, map_mul, look_num, h]
  ring

theorem L_comb {h h1 h2 h3 h4 : Skew 3} {c1 c2 c3 c4 : ℝ} (e : h = c1 • h1 + c2 • h2 + c3 • h3 + c4 • h4) :
    L (n := n) (K := K) h = (c1 : ℂ) • L h1 + (c2 : ℂ) • L h2 + (c3 : ℂ) • L h3 + (c4 : ℂ) • L h4 := by
  have g : ∀ a b, gen h a b = c1 * gen h1 a b + c2 * gen h2 a b + c3 * gen h3 a b + c4 * gen h4 a b := fun a b => by
    rw [e]
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  refine Fn.ext_der fun m => look_ext fun x => ?_
  simp only [Derivation.add_apply, Derivation.smul_apply, Algebra.smul_def, num_eq, L_co]
  rcases m with i | ⟨a, b⟩ | ⟨a, b⟩
  · simp only [turn, map_zero, mul_zero, add_zero]
  · simp only [turn, map_add, map_mul, look_num, look_u, g]; ring
  · simp only [turn, map_add, map_mul, look_num, look_w, g, star_add, star_mul', star_real]; ring

/-- The idle constraints. -/
noncomputable def l (i j : Fin 4) : Derivation ℂ (Fn n K) (Fn n K) := L (spin i j)

theorem l_anti (i j : Fin 4) : l (n := n) (K := K) i j = - l j i := by
  have e : spin i j = (-1 : ℝ) • spin j i + (0 : ℝ) • spin j i + (0 : ℝ) • spin j i + (0 : ℝ) • spin j i := by
    refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
    show Table.turn _ i j v r = (-1 : ℝ) * Table.turn _ j i v r + 0 * Table.turn _ j i v r + 0 * Table.turn _ j i v r +
      0 * Table.turn _ j i v r
    unfold Table.turn; ring
  unfold l
  refine Derivation.ext fun f => ?_
  rw [L_comb e]
  simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.neg_apply, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero]
  module

theorem mix_six {W : Fin 4 → Fin 4 → Fn n K} (hW : ∀ k m, W k m = - W m k) (f : Fn n K) : mix l W f =
    W 0 1 * l 0 1 f + W 0 2 * l 0 2 f + W 0 3 * l 0 3 f + W 1 2 * l 1 2 f + W 1 3 * l 1 3 f + W 2 3 * l 2 3 f := by
  have t : ∀ k m, W k m * l k m f = W m k * l m k f := fun k m => by
    rw [hW k m, l_anti k m, Derivation.neg_apply]; ring
  have o : ∀ k, W k k * l k k f = 0 := fun k => by
    have h : l k k f = - l k k f := by
      conv_lhs => rw [l_anti k k]
      rfl
    have h' : l k k f = 0 := by
      have two := two (K := ℂ) (B := Fn n K)
      linear_combination (algebraMap ℂ (Fn n K) 2⁻¹) * h - (l k k f) * two
    rw [h', mul_zero]
  have two := two (K := ℂ) (B := Fn n K)
  rw [mix_apply]
  simp only [Fin.sum_univ_four]
  rw [o, o, o, o, t 1 0, t 2 0, t 3 0, t 2 1, t 3 1, t 3 2]
  linear_combination (W 0 1 * l 0 1 f + W 0 2 * l 0 2 f + W 0 3 * l 0 3 f + W 1 2 * l 1 2 f + W 1 3 * l 1 3 f +
    W 2 3 * l 2 3 f) * two

/-- What a mix of idle constraints does to the basis. -/
noncomputable def turns (W : Fin 4 → Fin 4 → Fn n K) : Fin 2 → Fin 2 → Fn n K
  | 0, 0 => -(num (1 / 2) * W 0 3 + num (Complex.I / 2) * W 1 2)
  | 0, 1 => num (1 / 2) * (W 1 3 - W 0 1) + num (Complex.I / 2) * (W 0 2 - W 2 3)
  | 1, 0 => -(num (1 / 2) * (W 1 3 + W 0 1) + num (Complex.I / 2) * (W 0 2 + W 2 3))
  | 1, 1 => num (1 / 2) * W 0 3 + num (Complex.I / 2) * W 1 2
noncomputable def turns' (W : Fin 4 → Fin 4 → Fn n K) : Fin 2 → Fin 2 → Fn n K
  | 0, 0 => -(num (1 / 2) * W 0 3 - num (Complex.I / 2) * W 1 2)
  | 0, 1 => num (1 / 2) * (W 1 3 - W 0 1) - num (Complex.I / 2) * (W 0 2 - W 2 3)
  | 1, 0 => -(num (1 / 2) * (W 1 3 + W 0 1) - num (Complex.I / 2) * (W 0 2 + W 2 3))
  | 1, 1 => num (1 / 2) * W 0 3 - num (Complex.I / 2) * W 1 2

theorem mix_u {W : Fin 4 → Fin 4 → Fn n K} (hW : ∀ k m, W k m = - W m k) (a b : Fin 2) :
    mix l W (u a b) = u a 0 * turns W 0 b + u a 1 * turns W 1 b := by
  rw [mix_six hW]
  simp only [l, L_u]
  rw [gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3),
    gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3)]
  refine look_ext fun x => ?_
  revert b
  refine pair ?_ ?_ <;> simp [tab, turns] <;> ring

theorem mix_w {W : Fin 4 → Fin 4 → Fn n K} (hW : ∀ k m, W k m = - W m k) (a b : Fin 2) :
    mix l W (w a b) = w a 0 * turns' W 0 b + w a 1 * turns' W 1 b := by
  rw [mix_six hW]
  simp only [l, L_w]
  rw [gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3),
    gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3)]
  refine look_ext fun x => ?_
  revert b
  refine pair ?_ ?_ <;> simp [tab, turns'] <;> ring

theorem mix_z {W : Fin 4 → Fin 4 → Fn n K} (hW : ∀ k m, W k m = - W m k) (i : Fin n) : mix l W (z i) = 0 := by
  rw [mix_six hW]
  simp only [l, L_z, mul_zero, add_zero]

/-- Two equations with two unknowns. -/
theorem cancel {a b c d s t : Fn n K} (det : a * d - b * c = 1) (h1 : a * s + b * t = 0) (h2 : c * s + d * t = 0) :
    s = 0 ∧ t = 0 :=
  ⟨by linear_combination d * h1 - b * h2 - s * det, by linear_combination a * h2 - c * h1 - t * det⟩

/-- Amounts that do nothing are zero. -/
theorem still_zero {W : Fin 4 → Fin 4 → Fn n K} (hW : ∀ k m, W k m = - W m k) (h : mix l W = 0) : ∀ k m, W k m = 0 := by
  have hu : ∀ b, turns W 0 b = 0 ∧ turns W 1 b = 0 := fun b =>
    cancel det_u (by rw [← mix_u hW, h]; rfl) (by rw [← mix_u hW, h]; rfl)
  have hw : ∀ b, turns' W 0 b = 0 ∧ turns' W 1 b = 0 := fun b =>
    cancel det_w (by rw [← mix_w hW, h]; rfl) (by rw [← mix_w hW, h]; rfl)
  have six : ∀ x, look x (W 0 1) = 0 ∧ look x (W 0 2) = 0 ∧ look x (W 0 3) = 0 ∧ look x (W 1 2) = 0 ∧
      look x (W 1 3) = 0 ∧ look x (W 2 3) = 0 := fun x => by
    have h1 := congrArg (look x) (hu 0).1
    have h2 := congrArg (look x) (hu 0).2
    have h3 := congrArg (look x) (hu 1).1
    have h1' := congrArg (look x) (hw 0).1
    have h2' := congrArg (look x) (hw 0).2
    have h3' := congrArg (look x) (hw 1).1
    simp only [turns, turns', map_neg, map_add, map_sub, map_mul, look_num, map_zero] at h1 h2 h3 h1' h2' h3'
    have I2 := Complex.I_mul_I
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -(1 / 2) * (h2 + h3 + h2' + h3')
    · linear_combination (Complex.I / 2) * (h2 - h3 - h2' + h3') + (look x (W 0 2)) * I2
    · linear_combination -h1 - h1'
    · linear_combination Complex.I * (h1 - h1') + (look x (W 1 2)) * I2
    · linear_combination (1 / 2) * (h3 + h3' - h2 - h2')
    · linear_combination (Complex.I / 2) * (h2 + h3 - h2' - h3') + (look x (W 2 3)) * I2
  have same : ∀ x k, look x (W k k) = 0 := fun x k => by
    have := congrArg (look x) (hW k k)
    rw [map_neg] at this
    linear_combination (1 / 2) * this
  have flip : ∀ x k m, look x (W m k) = 0 → look x (W k m) = 0 := fun x k m h => by
    rw [hW k m, map_neg, h, neg_zero]
  intro k m
  refine look_ext fun x => ?_
  rw [map_zero]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := six x
  fin_cases k <;> fin_cases m
  · exact same x _
  · exact h01
  · exact h02
  · exact h03
  · exact flip x _ _ h01
  · exact same x _
  · exact h12
  · exact h13
  · exact flip x _ _ h02
  · exact flip x _ _ h12
  · exact same x _
  · exact h23
  · exact flip x _ _ h03
  · exact flip x _ _ h13
  · exact flip x _ _ h23
  · exact same x _

/-! ## The commutator as an idle constraint -/

/-- A turn of the directions, seen from the reading. -/
noncomputable def cell (t y : Fin 2 → Fin 2 → Fn n K) (a b : Fin 2) : Fn n K :=
  match a with
  | 0 => y 1 1 * (t 0 0 * y 0 b + t 0 1 * y 1 b) - y 0 1 * (t 1 0 * y 0 b + t 1 1 * y 1 b)
  | 1 => y 0 0 * (t 1 0 * y 0 b + t 1 1 * y 1 b) - y 1 0 * (t 0 0 * y 0 b + t 0 1 * y 1 b)

theorem cell_trace {t y : Fin 2 → Fin 2 → Fn n K} (h : t 1 1 = - t 0 0) : cell t y 1 1 = - cell t y 0 0 := by
  simp only [cell, h]; ring

theorem cell_back {t y : Fin 2 → Fin 2 → Fn n K} (det : y 0 0 * y 1 1 - y 0 1 * y 1 0 = 1) (b : Fin 2) :
    ∀ a, y a 0 * cell t y 0 b + y a 1 * cell t y 1 b = t a 0 * y 0 b + t a 1 * y 1 b := by
  refine pair ?_ ?_ <;> simp only [cell]
  · linear_combination (t 0 0 * y 0 b + t 0 1 * y 1 b) * det
  · linear_combination (t 1 0 * y 0 b + t 1 1 * y 1 b) * det

/-- The amounts of the six idle constraints in a turn A of the basis. -/
noncomputable def amounts (A A' : Fin 2 → Fin 2 → Fn n K) : Fin 4 → Fin 4 → Fn n K
  | 0, 1 => -(num (1 / 2) * (A 0 1 + A 1 0 + A' 0 1 + A' 1 0))
  | 1, 0 => num (1 / 2) * (A 0 1 + A 1 0 + A' 0 1 + A' 1 0)
  | 0, 2 => num (Complex.I / 2) * (A 1 0 - A 0 1 - A' 1 0 + A' 0 1)
  | 2, 0 => -(num (Complex.I / 2) * (A 1 0 - A 0 1 - A' 1 0 + A' 0 1))
  | 0, 3 => -(A 0 0 + A' 0 0)
  | 3, 0 => A 0 0 + A' 0 0
  | 1, 2 => num Complex.I * (A 0 0 - A' 0 0)
  | 2, 1 => -(num Complex.I * (A 0 0 - A' 0 0))
  | 1, 3 => -(num (1 / 2) * (A 1 0 - A 0 1 + A' 1 0 - A' 0 1))
  | 3, 1 => num (1 / 2) * (A 1 0 - A 0 1 + A' 1 0 - A' 0 1)
  | 2, 3 => num (Complex.I / 2) * (A 0 1 + A 1 0 - A' 0 1 - A' 1 0)
  | 3, 2 => -(num (Complex.I / 2) * (A 0 1 + A 1 0 - A' 0 1 - A' 1 0))
  | _, _ => 0

theorem amounts_anti (A A' : Fin 2 → Fin 2 → Fn n K) (k m : Fin 4) : amounts A A' k m = - amounts A A' m k := by
  fin_cases k <;> fin_cases m <;> simp only [amounts, neg_neg, neg_zero]

theorem amounts_turns {A A' : Fin 2 → Fin 2 → Fn n K} (h : A 1 1 = - A 0 0) : ∀ a b, turns (amounts A A') a b = A a b := by
  have I2 := Complex.I_mul_I
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;> refine look_ext fun x => ?_ <;>
    simp only [turns, amounts, h, map_neg, map_add, map_sub, map_mul, look_num]
  · linear_combination -(1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2
  · linear_combination -(1 / 2) * (look x (A 0 1) - look x (A' 0 1)) * I2
  · linear_combination -(1 / 2) * (look x (A 1 0) - look x (A' 1 0)) * I2
  · linear_combination (1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2

theorem amounts_turns' {A A' : Fin 2 → Fin 2 → Fn n K} (h : A' 1 1 = - A' 0 0) : ∀ a b, turns' (amounts A A') a b = A' a b := by
  have I2 := Complex.I_mul_I
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;> refine look_ext fun x => ?_ <;>
    simp only [turns', amounts, h, map_neg, map_add, map_sub, map_mul, look_num]
  · linear_combination (1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2
  · linear_combination (1 / 2) * (look x (A 0 1) - look x (A' 0 1)) * I2
  · linear_combination (1 / 2) * (look x (A 1 0) - look x (A' 1 0)) * I2
  · linear_combination -(1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2

/-! ## What the clocks do -/

theorem e_sign (k m : Fin 4) : Light.sign 3 k * δ k m = Light.sign 3 m * δ m k := by
  unfold δ
  by_cases h : k = m
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem signs_d (j k : Fin 4) : d signs j k = ((d (Light.sign 3) j k : ℝ) : ℂ) := by
  unfold d δ signs
  split_ifs <;> simp

theorem spin_spin (i j k m : Fin 4) : com (l (n := n) (K := K) i j) (l k m) =
    d signs j k • l i m - d signs i k • l j m - d signs j m • l i k + d signs i m • l j k := by
  have e : comm (spin i j) (spin k m) = d (Light.sign 3) j k • spin i m + (-d (Light.sign 3) i k) • spin j m +
      (-d (Light.sign 3) j m) • spin i k + d (Light.sign 3) i m • spin j k := by
    refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
    show Table.turn _ i j (Table.turn _ k m v) r - Table.turn _ k m (Table.turn _ i j v) r =
      d _ j k * Table.turn _ i m v r + (-d _ i k) * Table.turn _ j m v r + (-d _ j m) * Table.turn _ i k v r +
        d _ i m * Table.turn _ j k v r
    simp only [Table.turn, d]
    linear_combination -(δ r k * Light.sign 3 j * v j) * e_sign m i + (δ r k * Light.sign 3 i * v i) * e_sign m j +
      (δ r m * Light.sign 3 j * v j) * e_sign k i - (δ r m * Light.sign 3 i * v i) * e_sign k j
  unfold l
  rw [L_L, L_comb e]
  simp only [signs_d]
  refine Derivation.ext fun f => ?_
  simp only [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Complex.ofReal_neg]
  module

theorem unit (i : Fin 4) : signs i * signs i = 1 := by
  unfold signs
  rw [← Complex.ofReal_mul, sign_unit, Complex.ofReal_one]

/-! ## Interacting constraints -/

/-- Shifts of the clocks for each direction v that turn the basis by the
    matrices om. -/
structure Steps (P : (Fin 4 → ℝ) → Derivation ℂ (Fn n K) (Fn n K)) (om om' : (Fin 4 → ℝ) → Fin 2 → Fin 2 → Fn n K) :
    Prop where
  on_u : ∀ v a b, P v (u a b) = om v a 0 * u 0 b + om v a 1 * u 1 b
  on_w : ∀ v a b, P v (w a b) = om' v a 0 * w 0 b + om' v a 1 * w 1 b
  /-- a turn of the directions turns the shift -/
  turn : ∀ h v, com (L h) (P v) = P (h.1 v)
  sum : ∀ {v v1 v2 : Fin 4 → ℝ} {c1 c2 : ℝ}, v = c1 • v1 + c2 • v2 → P v = (c1 : ℂ) • P v1 + (c2 : ℂ) • P v2

variable {P : (Fin 4 → ℝ) → Derivation ℂ (Fn n K) (Fn n K)} {om om' : (Fin 4 → ℝ) → Fin 2 → Fin 2 → Fn n K}

theorem Steps.on_X (T : Steps P om om') (v v' : Fin 4 → ℝ) (a b : Fin 2) : P v (X v' a b) =
    om v a 0 * X v' 0 b + om v a 1 * X v' 1 b + (om' v b 0 * X v' a 0 + om' v b 1 * X v' a 1) := by
  simp only [X, map_add, Derivation.leibniz, D_num, T.on_u, T.on_w, smul_eq_mul, mul_zero]
  ring

/-- What the commutator of two interacting constraints does to the basis. -/
noncomputable def turned (P : (Fin 4 → ℝ) → Derivation ℂ (Fn n K) (Fn n K)) (om : (Fin 4 → ℝ) → Fin 2 → Fin 2 → Fn n K)
    (v v' : Fin 4 → ℝ) (a b : Fin 2) : Fn n K :=
  P v (om v' a b) - P v' (om v a b) + (om v' a 0 * om v 0 b + om v' a 1 * om v 1 b - (om v a 0 * om v' 0 b + om v a 1 * om v' 1 b))

theorem Steps.com_u (T : Steps P om om') (v v' : Fin 4 → ℝ) (a b : Fin 2) : com (P v) (P v') (u a b) =
    turned P om v v' a 0 * u 0 b + turned P om v v' a 1 * u 1 b := by
  rw [com_apply, T.on_u, T.on_u]
  simp only [turned, map_add, Derivation.leibniz, T.on_u, smul_eq_mul]
  ring
theorem Steps.com_w (T : Steps P om om') (v v' : Fin 4 → ℝ) (a b : Fin 2) : com (P v) (P v') (w a b) =
    turned P om' v v' a 0 * w 0 b + turned P om' v v' a 1 * w 1 b := by
  rw [com_apply, T.on_w, T.on_w]
  simp only [turned, map_add, Derivation.leibniz, T.on_w, smul_eq_mul]
  ring

theorem turned_trace {om : (Fin 4 → ℝ) → Fin 2 → Fin 2 → Fn n K} (h : ∀ v, om v 1 1 = - om v 0 0) (v v' : Fin 4 → ℝ) :
    turned P om v v' 1 1 = - turned P om v v' 0 0 := by
  simp only [turned, h, map_neg]; ring

/-- If the clocks do not notice at which place and time two shifts act first,
    the commutator is an idle constraint. -/
theorem Steps.closed (T : Steps P om om') (h : ∀ v, om v 1 1 = - om v 0 0) (h' : ∀ v, om' v 1 1 = - om' v 0 0)
    {v v' : Fin 4 → ℝ} (hz : ∀ i, com (P v) (P v') (z i) = 0) :
    com (P v) (P v') = mix l (amounts (cell (turned P om v v') u) (cell (turned P om' v v') w)) := by
  have anti := amounts_anti (cell (turned P om v v') u) (cell (turned P om' v v') w)
  refine shift_ext (fun i => ?_) (fun a b => ?_) fun a b => ?_
  · exact (hz i).trans (mix_z anti i).symm
  · refine (T.com_u v v' a b).trans (Eq.trans ?_ (mix_u anti a b).symm)
    rw [amounts_turns (cell_trace (turned_trace h v v')), amounts_turns (cell_trace (turned_trace h v v')), cell_back det_u]
  · refine (T.com_w v v' a b).trans (Eq.trans ?_ (mix_w anti a b).symm)
    rw [amounts_turns' (cell_trace (turned_trace h' v v')), amounts_turns' (cell_trace (turned_trace h' v v')), cell_back det_w]

theorem Steps.idle (T : Steps P om om') (i j k : Fin 4) : com (l i j) (P (Pi.single k 1)) =
    d signs j k • P (Pi.single i 1) - d signs i k • P (Pi.single j 1) := by
  have e : (spin i j).1 (Pi.single k 1) = d (Light.sign 3) j k • (Pi.single i 1 : Fin 4 → ℝ) +
      (-d (Light.sign 3) i k) • (Pi.single j 1 : Fin 4 → ℝ) := by
    funext r
    show Table.turn _ i j _ r = _
    simp only [Table.turn, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, δ]; ring
  unfold l
  rw [T.turn, T.sum e, signs_d, signs_d]
  refine Derivation.ext fun f => ?_
  simp only [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Complex.ofReal_neg]
  module

/-- Amounts of the four directions that add up to nothing are zero. -/
theorem no_motion {f : Fin 4 → Fn n K} (h : ∀ a b, ∑ k, f k * X (Pi.single k 1) a b = 0) (k : Fin 4) : f k = 0 := by
  have I2 := Complex.I_mul_I
  let M : Fin 2 → Fin 2 → Fn n K := fun c d => ∑ k, f k * num (pauli (Pi.single k 1) c d)
  have split : ∀ a b, w b 0 * (u a 0 * M 0 0 + u a 1 * M 1 0) + w b 1 * (u a 0 * M 0 1 + u a 1 * M 1 1) = 0 := fun a b => by
    rw [← h a b]
    simp only [M, X, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  obtain ⟨a0, a1⟩ := cancel det_w (split 0 0) (split 0 1)
  obtain ⟨b0, b1⟩ := cancel det_w (split 1 0) (split 1 1)
  obtain ⟨m00, m10⟩ := cancel det_u a0 b0
  obtain ⟨m01, m11⟩ := cancel det_u a1 b1
  refine look_ext fun x => ?_
  have a := congrArg (look x) m00
  have b := congrArg (look x) m01
  have c := congrArg (look x) m10
  have e := congrArg (look x) m11
  simp only [M, Fin.sum_univ_four] at a b c e
  simp [pauli] at a b c e
  rw [map_zero]
  fin_cases k
  · show look x (f 0) = 0; linear_combination (1 / 2) * (a + e)
  · show look x (f 1) = 0; linear_combination (1 / 2) * (b + c)
  · show look x (f 2) = 0; linear_combination (Complex.I / 2) * (b - c) + look x (f 2) * I2
  · show look x (f 3) = 0; linear_combination (1 / 2) * (a - e)

#print axioms L_L
#print axioms gen_spin
#print axioms mix_u
#print axioms still_zero
#print axioms spin_spin
#print axioms Steps.closed
#print axioms Steps.idle
#print axioms no_motion
end Frame
