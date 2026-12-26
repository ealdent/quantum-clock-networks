import Bundle
import Sign

/- The shifts of the readings in a spacetime of negative curvature with a wave
   of constant strength ε, and their commutators. Kaigorodov found this
   spacetime (α = 5/2). -/
namespace Motion
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle
open Light hiding ray

/-! ## The functions of the readings -/

/-- The five numbers for the place and time. -/
noncomputable def z (i : Fin 5) : Fn := co (.inl i)
/-- The four numbers for direction and speed. -/
noncomputable def u (a b : Fin 2) : Fn := co (.inr (.inl (a, b)))
/-- Their conjugates. -/
noncomputable def w (a b : Fin 2) : Fn := co (.inr (.inr (a, b)))
noncomputable def num (c : ℂ) : Fn := algebraMap ℂ Fn c

variable (x : Reading)
@[simp] theorem look_z (i : Fin 5) : look x (z i) = x.z i := look_co x _
@[simp] theorem look_u (a b : Fin 2) : look x (u a b) = x.G a b := look_co x _
@[simp] theorem look_w (a b : Fin 2) : look x (w a b) = star (x.G a b) := look_co x _
@[simp] theorem look_num (c : ℂ) : look x (num c) = c := (look x).commutes c

theorem det_u : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1 := look_ext fun x => by simpa using x.det
theorem det_w : w 0 0 * w 1 1 - w 0 1 * w 1 0 = 1 := look_ext fun x => by
  have := congrArg star x.det
  simpa using this

/-- The matrix of a direction v, seen from the reading. -/
noncomputable def X (v : Fin 4 → ℝ) (a b : Fin 2) : Fn :=
  u a 0 * num (pauli v 0 0) * w b 0 + u a 0 * num (pauli v 0 1) * w b 1 +
    u a 1 * num (pauli v 1 0) * w b 0 + u a 1 * num (pauli v 1 1) * w b 1

variable (α ε : ℝ)

/-- Two parts of a direction across the wave. -/
noncomputable def ex (Y : Fin 2 → Fin 2 → Fn) : Fn := num (1 / 2) * (Y 0 1 + Y 1 0)
noncomputable def ey (Y : Fin 2 → Fin 2 → Fn) : Fn := num (Complex.I / 2) * (Y 0 1 - Y 1 0)

/-- How the basis turns along a direction. -/
noncomputable def om (Y : Fin 2 → Fin 2 → Fn) : Fin 2 → Fin 2 → Fn
  | 0, 0 => -(num ((α - 1) / 2) * ex Y + num (Complex.I / 2) * ey Y)
  | 0, 1 => num (1 / 2) * (Y 0 0 + num ε * Y 1 1)
  | 1, 0 => num (1 / 2) * Y 1 1
  | 1, 1 => num ((α - 1) / 2) * ex Y + num (Complex.I / 2) * ey Y
/-- The conjugate of the same. -/
noncomputable def om' (Y : Fin 2 → Fin 2 → Fn) : Fin 2 → Fin 2 → Fn
  | 0, 0 => -(num ((α - 1) / 2) * ex Y - num (Complex.I / 2) * ey Y)
  | 0, 1 => num (1 / 2) * (Y 0 0 + num ε * Y 1 1)
  | 1, 0 => num (1 / 2) * Y 1 1
  | 1, 1 => num ((α - 1) / 2) * ex Y - num (Complex.I / 2) * ey Y

/-- The velocities of the interacting constraint for the direction v. -/
noncomputable def go (v : Fin 4 → ℝ) : Name → Fn
  | .inl 0 => ex (X v)
  | .inl 1 => -(num (α / 2) * ex (X v) * z 1)
  | .inl 2 => X v 0 0 - ex (X v) * (num α * z 2 + num ε * z 3)
  | .inl 3 => X v 1 1 - ex (X v) * (num (2 - α) * z 3)
  | .inl 4 => ey (X v) - ex (X v) * z 4
  | .inr (.inl (a, b)) => om α ε (X v) a 0 * u 0 b + om α ε (X v) a 1 * u 1 b
  | .inr (.inr (a, b)) => om' α ε (X v) a 0 * w 0 b + om' α ε (X v) a 1 * w 1 b

/-- The velocities of an idle constraint. -/
noncomputable def turn (h : Skew 3) : Name → Fn
  | .inl _ => 0
  | .inr (.inl (a, b)) => u a 0 * num (gen h 0 b) + u a 1 * num (gen h 1 b)
  | .inr (.inr (a, b)) => w a 0 * num (star (gen h 0 b)) + w a 1 * num (star (gen h 1 b))

theorem herm (v : Fin 4 → ℝ) (a b : Fin 2) : star (pauli v a b) = pauli v b a := (pauli_hermitian v).apply b a

theorem look_X (v : Fin 4 → ℝ) (a b : Fin 2) : star (look x (X v a b)) = look x (X v b a) := by
  simp only [X, map_add, map_mul, look_u, look_w, look_num, star_add, star_mul', herm, star_star]
  ring

theorem real_of {c : ℂ} (h : star c = c) : ∃ t : ℝ, c = t := ⟨c.re, (Complex.conj_eq_iff_re.mp h).symm⟩

theorem tangent_of {f : Name → Fn} (h1 : ∀ x i, star (look x (f (.inl i))) = look x (f (.inl i)))
    (h2 : ∀ x, ∃ a b c : ℂ, ∀ j, look x (f (.inr (.inl (0, j)))) = a * x.G 0 j + b * x.G 1 j ∧
      look x (f (.inr (.inl (1, j)))) = c * x.G 0 j - a * x.G 1 j)
    (h3 : ∀ x a b, look x (f (.inr (.inr (a, b)))) = star (look x (f (.inr (.inl (a, b)))))) : Tangent f :=
  fun x => ⟨fun i => real_of (h1 x i), h2 x, fun a => h3 x a.1 a.2⟩

theorem five {Q : Fin 5 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) (i : Fin 5) : Q i := by
  fin_cases i <;> assumption
theorem pair {Q : Fin 2 → Prop} (h0 : Q 0) (h1 : Q 1) (i : Fin 2) : Q i := by
  fin_cases i <;> assumption

theorem look_ex (v : Fin 4 → ℝ) : star (look x (ex (X v))) = look x (ex (X v)) := by
  have half : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [ex, map_add, map_mul, look_num, star_mul', star_add, look_X, half]; ring
theorem look_ey (v : Fin 4 → ℝ) : star (look x (ey (X v))) = look x (ey (X v)) := by
  have half : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by simp; ring
  simp only [ey, map_sub, map_mul, look_num, star_mul', star_sub, look_X, half]; ring

theorem star_real (t : ℝ) : star (t : ℂ) = t := Complex.conj_ofReal t
theorem star_one_half : star (1 / 2 : ℂ) = 1 / 2 := by simp
theorem star_I_half : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by simp; ring
theorem star_half : star ((α : ℂ) / 2) = α / 2 := by simp
theorem star_two : star (2 : ℂ) = 2 := by simp
theorem star_less : star (((α : ℂ) - 1) / 2) = (α - 1) / 2 := by simp

theorem look_om (v : Fin 4 → ℝ) : ∀ a b, look x (om' α ε (X v) a b) = star (look x (om α ε (X v) a b)) := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om, om', map_add, map_sub, map_neg, map_mul, look_num, star_add, star_neg, star_mul', look_X, look_ex, look_ey,
      star_one_half, star_I_half, star_less, star_real] <;> ring

theorem go_tangent (v : Fin 4 → ℝ) : Tangent (go α ε v) := by
  refine tangent_of (fun x => five ?_ ?_ ?_ ?_ ?_) (fun x => ⟨look x (om α ε (X v) 0 0), look x (om α ε (X v) 0 1),
    look x (om α ε (X v) 1 0), fun j => ⟨?_, ?_⟩⟩) fun x a b => ?_
  iterate 5
    · simp only [go, map_add, map_sub, map_neg, map_mul, look_num, look_z, star_add, star_sub, star_neg, star_mul', look_X,
        look_ex, look_ey, star_half, star_two, star_real]
  · simp only [go, map_add, map_mul, look_u]
  · have : om α ε (X v) 1 1 = - om α ε (X v) 0 0 := by simp only [om, neg_neg]
    simp only [go, map_add, map_mul, map_neg, look_u, this]; ring
  · simp only [go, map_add, map_mul, look_u, look_w, look_om, star_add, star_mul']

theorem gen_trace (h : Skew 3) : gen h 1 1 = - gen h 0 0 := by
  show gam _ _ _ _ _ _ 1 1 = - gam _ _ _ _ _ _ 0 0
  apply Complex.ext <;> simp [gam] <;> ring

theorem turn_tangent (h : Skew 3) : Tangent (turn h) := by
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

/-- The interacting constraint for the direction v. -/
noncomputable def P (v : Fin 4 → ℝ) : Derivation ℂ Fn Fn := (go_tangent α ε v).make.choose
theorem P_co (v : Fin 4 → ℝ) (n : Name) : P α ε v (co n) = go α ε v n := (go_tangent α ε v).make.choose_spec n
/-- The idle constraint for the motion h. -/
noncomputable def L (h : Skew 3) : Derivation ℂ Fn Fn := (turn_tangent h).make.choose
theorem L_co (h : Skew 3) (n : Name) : L h (co n) = turn h n := (turn_tangent h).make.choose_spec n

theorem L_z (h : Skew 3) (i : Fin 5) : L h (z i) = 0 := L_co h _
theorem L_u (h : Skew 3) (a b : Fin 2) : L h (u a b) = u a 0 * num (gen h 0 b) + u a 1 * num (gen h 1 b) := L_co h _
theorem L_w (h : Skew 3) (a b : Fin 2) :
    L h (w a b) = w a 0 * num (star (gen h 0 b)) + w a 1 * num (star (gen h 1 b)) := L_co h _
theorem P_u (v : Fin 4 → ℝ) (a b : Fin 2) :
    P α ε v (u a b) = om α ε (X v) a 0 * u 0 b + om α ε (X v) a 1 * u 1 b := P_co α ε v _
theorem P_w (v : Fin 4 → ℝ) (a b : Fin 2) :
    P α ε v (w a b) = om' α ε (X v) a 0 * w 0 b + om' α ε (X v) a 1 * w 1 b := P_co α ε v _
theorem P_z (v : Fin 4 → ℝ) (i : Fin 5) : P α ε v (z i) = go α ε v (.inl i) := P_co α ε v _
theorem D_num (D : Derivation ℂ Fn Fn) (c : ℂ) : D (num c) = 0 := D.map_algebraMap c
theorem shift_ext {D E : Derivation ℂ Fn Fn} (hz : ∀ i, D (z i) = E (z i)) (hu : ∀ a b, D (u a b) = E (u a b))
    (hw : ∀ a b, D (w a b) = E (w a b)) : D = E := Fn.ext_der fun n => by
  rcases n with i | ⟨a, b⟩ | ⟨a, b⟩
  · exact hz i
  · exact hu a b
  · exact hw a b
theorem num_eq (c : ℂ) : algebraMap ℂ Fn c = num c := rfl

attribute [irreducible] z u w num X ex ey om om'

/-! ## The commutators with idle constraints -/

theorem L_X (h : Skew 3) (v : Fin 4 → ℝ) (a b : Fin 2) : L h (X v a b) = X (h.1 v) a b := by
  have e : ∀ c d, pauli (h.1 v) c d = gen h c 0 * pauli v 0 d + gen h c 1 * pauli v 1 d +
      (pauli v c 0 * star (gen h d 0) + pauli v c 1 * star (gen h d 1)) := fun c d => by
    rw [← gen_pauli]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine look_ext fun x => ?_
  unfold X
  simp only [map_add, Derivation.leibniz, D_num, L_u, L_w, smul_eq_mul, map_mul, look_u, look_w, look_num, e, map_zero]
  ring

theorem L_ex (h : Skew 3) (v : Fin 4 → ℝ) : L h (ex (X v)) = ex (X (h.1 v)) := by
  simp only [ex, Derivation.leibniz, D_num, map_add, L_X, smul_eq_mul, mul_zero, add_zero]
theorem L_ey (h : Skew 3) (v : Fin 4 → ℝ) : L h (ey (X v)) = ey (X (h.1 v)) := by
  simp only [ey, Derivation.leibniz, D_num, map_sub, L_X, smul_eq_mul, mul_zero, add_zero]
theorem L_om (h : Skew 3) (v : Fin 4 → ℝ) : ∀ a b, L h (om α ε (X v) a b) = om α ε (X (h.1 v)) a b := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om, Derivation.leibniz, D_num, map_add, map_neg, L_X, L_ex, L_ey, smul_eq_mul, mul_zero, add_zero]
theorem L_om' (h : Skew 3) (v : Fin 4 → ℝ) : ∀ a b, L h (om' α ε (X v) a b) = om' α ε (X (h.1 v)) a b := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om', Derivation.leibniz, D_num, map_add, map_neg, map_sub, L_X, L_ex, L_ey, smul_eq_mul, mul_zero, add_zero]

/-- An idle constraint turns the direction of an interacting one. -/
theorem L_P (h : Skew 3) (v : Fin 4 → ℝ) : com (L h) (P α ε v) = P α ε (h.1 v) := by
  refine Fn.ext_der fun n => ?_
  rw [com_apply, P_co, P_co, L_co]
  rcases n with i | ⟨a, b⟩ | ⟨a, b⟩
  · revert i
    refine five ?_ ?_ ?_ ?_ ?_ <;>
      simp only [go, turn, map_add, map_sub, map_neg, Derivation.leibniz, D_num, L_X, L_z, L_ex, L_ey, smul_eq_mul, map_zero,
        mul_zero, add_zero, zero_add, sub_zero] <;> ring
  · simp only [go, turn, map_add, Derivation.leibniz, D_num, L_om, L_u, P_u, smul_eq_mul, mul_zero, zero_add]; ring
  · simp only [go, turn, map_add, Derivation.leibniz, D_num, L_om', L_w, P_w, smul_eq_mul, mul_zero, zero_add]; ring

theorem L_L (h k : Skew 3) : com (L h) (L k) = L (comm h k) := by
  have e : ∀ c d, gen (comm h k) c d = gen h c 0 * gen k 0 d + gen h c 1 * gen k 1 d -
      (gen k c 0 * gen h 0 d + gen k c 1 * gen h 1 d) := fun c d => by
    rw [gen_comm]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine Fn.ext_der fun n => look_ext fun x => ?_
  rw [com_apply, L_co, L_co, L_co]
  rcases n with i | ⟨a, b⟩ | ⟨a, b⟩
  · simp [turn]
  · simp only [turn, map_add, map_sub, Derivation.leibniz, D_num, L_u, smul_eq_mul, mul_zero, zero_add, map_mul, look_u,
      look_num, e]
    ring
  · simp only [turn, map_add, map_sub, Derivation.leibniz, D_num, L_w, smul_eq_mul, mul_zero, zero_add, map_mul, look_w,
      look_num, e, star_add, star_sub, star_mul']
    ring

/-! ## The commutators of two interacting constraints -/

theorem P_X (v v' : Fin 4 → ℝ) (a b : Fin 2) : P α ε v (X v' a b) =
    om α ε (X v) a 0 * X v' 0 b + om α ε (X v) a 1 * X v' 1 b +
      (om' α ε (X v) b 0 * X v' a 0 + om' α ε (X v) b 1 * X v' a 1) := by
  simp only [X, map_add, Derivation.leibniz, D_num, P_u, P_w, smul_eq_mul, mul_zero]
  ring

/-- What the commutator of two interacting constraints does to the basis. -/
noncomputable def turned (v v' : Fin 4 → ℝ) (a b : Fin 2) : Fn :=
  P α ε v (om α ε (X v') a b) - P α ε v' (om α ε (X v) a b) +
    (om α ε (X v') a 0 * om α ε (X v) 0 b + om α ε (X v') a 1 * om α ε (X v) 1 b -
      (om α ε (X v) a 0 * om α ε (X v') 0 b + om α ε (X v) a 1 * om α ε (X v') 1 b))
noncomputable def turned' (v v' : Fin 4 → ℝ) (a b : Fin 2) : Fn :=
  P α ε v (om' α ε (X v') a b) - P α ε v' (om' α ε (X v) a b) +
    (om' α ε (X v') a 0 * om' α ε (X v) 0 b + om' α ε (X v') a 1 * om' α ε (X v) 1 b -
      (om' α ε (X v) a 0 * om' α ε (X v') 0 b + om' α ε (X v) a 1 * om' α ε (X v') 1 b))

theorem com_u (v v' : Fin 4 → ℝ) (a b : Fin 2) : com (P α ε v) (P α ε v') (u a b) =
    turned α ε v v' a 0 * u 0 b + turned α ε v v' a 1 * u 1 b := by
  rw [com_apply, P_u, P_u]
  simp only [turned, map_add, Derivation.leibniz, P_u, smul_eq_mul]
  ring
theorem com_w (v v' : Fin 4 → ℝ) (a b : Fin 2) : com (P α ε v) (P α ε v') (w a b) =
    turned' α ε v v' a 0 * w 0 b + turned' α ε v v' a 1 * w 1 b := by
  rw [com_apply, P_w, P_w]
  simp only [turned', map_add, Derivation.leibniz, P_w, smul_eq_mul]
  ring

theorem om_trace (Y : Fin 2 → Fin 2 → Fn) : om α ε Y 1 1 = - om α ε Y 0 0 := by simp only [om, neg_neg]
theorem om'_trace (Y : Fin 2 → Fin 2 → Fn) : om' α ε Y 1 1 = - om' α ε Y 0 0 := by simp only [om', neg_neg]
theorem turned_trace (v v' : Fin 4 → ℝ) : turned α ε v v' 1 1 = - turned α ε v v' 0 0 := by
  simp only [turned, om_trace, map_neg]; ring
theorem turned'_trace (v v' : Fin 4 → ℝ) : turned' α ε v v' 1 1 = - turned' α ε v v' 0 0 := by
  simp only [turned', om'_trace, map_neg]; ring

/-- The clocks do not notice at which place and time the constraints act
    first. -/
theorem com_z (v v' : Fin 4 → ℝ) : ∀ i, com (P α ε v) (P α ε v') (z i) = 0 := by
  have Pe : ∀ v v', P α ε v (ex (X v')) = num (1 / 2) * (P α ε v (X v' 0 1) + P α ε v (X v' 1 0)) := fun v v' => by
    simp only [ex, Derivation.leibniz, D_num, map_add, smul_eq_mul, mul_zero, add_zero]
  have Pf : ∀ v v', P α ε v (ey (X v')) = num (Complex.I / 2) * (P α ε v (X v' 0 1) - P α ε v (X v' 1 0)) := fun v v' => by
    simp only [ey, Derivation.leibniz, D_num, map_sub, smul_eq_mul, mul_zero, add_zero]
  have I3 : Complex.I ^ 3 = - Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  refine five ?_ ?_ ?_ ?_ ?_ <;> refine look_ext fun x => ?_ <;>
    simp only [com_apply, P_z, go, map_add, map_sub, map_neg, Derivation.leibniz, D_num, smul_eq_mul, mul_zero, add_zero,
      Pe, Pf, P_X, map_mul, look_num, look_z, om, om', map_zero] <;>
    simp only [ex, ey, map_add, map_sub, map_mul, look_num] <;>
    first | ring1 | (ring_nf; simp only [I3]; ring1)

/-! ## Every such commutator is an idle constraint -/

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

/-! ## Mixtures of constraints -/

theorem X_comb {v v1 v2 : Fin 4 → ℝ} {c1 c2 : ℝ} (e : v = c1 • v1 + c2 • v2) (a b : Fin 2) :
    X v a b = num c1 * X v1 a b + num c2 * X v2 a b := by
  have h : ∀ a b, pauli v a b = c1 * pauli v1 a b + c2 * pauli v2 a b := fun a b => by
    rw [e, map_add, map_smul, map_smul]
    simp
  refine look_ext fun x => ?_
  simp only [X, map_add, map_mul, look_num, h]
  ring

theorem P_comb {v v1 v2 : Fin 4 → ℝ} {c1 c2 : ℝ} (e : v = c1 • v1 + c2 • v2) :
    P α ε v = (c1 : ℂ) • P α ε v1 + (c2 : ℂ) • P α ε v2 := by
  have hx : ex (X v) = num c1 * ex (X v1) + num c2 * ex (X v2) := by simp only [ex, X_comb e]; ring
  have hy : ey (X v) = num c1 * ey (X v1) + num c2 * ey (X v2) := by simp only [ey, X_comb e]; ring
  have ho : ∀ a b, om α ε (X v) a b = num c1 * om α ε (X v1) a b + num c2 * om α ε (X v2) a b := by
    refine pair (pair ?_ ?_) (pair ?_ ?_) <;> simp only [om, hx, hy, X_comb e] <;> ring
  have ho' : ∀ a b, om' α ε (X v) a b = num c1 * om' α ε (X v1) a b + num c2 * om' α ε (X v2) a b := by
    refine pair (pair ?_ ?_) (pair ?_ ?_) <;> simp only [om', hx, hy, X_comb e] <;> ring
  refine Fn.ext_der fun n => ?_
  rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, Algebra.smul_def, Algebra.smul_def, num_eq, num_eq,
    P_co, P_co, P_co]
  rcases n with i | ⟨a, b⟩ | ⟨a, b⟩
  · revert i
    refine five ?_ ?_ ?_ ?_ ?_ <;> simp only [go, hx, hy, X_comb e] <;> ring
  · simp only [go, ho]; ring
  · simp only [go, ho']; ring

theorem L_comb {h h1 h2 h3 h4 : Skew 3} {c1 c2 c3 c4 : ℝ} (e : h = c1 • h1 + c2 • h2 + c3 • h3 + c4 • h4) :
    L h = (c1 : ℂ) • L h1 + (c2 : ℂ) • L h2 + (c3 : ℂ) • L h3 + (c4 : ℂ) • L h4 := by
  have g : ∀ a b, gen h a b = c1 * gen h1 a b + c2 * gen h2 a b + c3 * gen h3 a b + c4 * gen h4 a b := fun a b => by
    rw [e]
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  refine Fn.ext_der fun n => look_ext fun x => ?_
  simp only [Derivation.add_apply, Derivation.smul_apply, Algebra.smul_def, num_eq, L_co]
  rcases n with i | ⟨a, b⟩ | ⟨a, b⟩
  · simp only [turn, map_zero, mul_zero, add_zero]
  · simp only [turn, map_add, map_mul, look_num, look_u, g]; ring
  · simp only [turn, map_add, map_mul, look_num, look_w, g, star_add, star_mul', star_real]; ring

#print axioms L_P
#print axioms L_L
#print axioms com_z
#print axioms com_u
#print axioms gen_spin
end Motion
