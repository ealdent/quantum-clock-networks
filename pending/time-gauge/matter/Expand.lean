import Frame
import Sign

/- The shifts of the readings in a universe that expands evenly and contains
   matter. The rate of expansion H falls as H' = -k H², so that lengths grow
   as the power 1/k of time. With k = 3/2 this is a universe filled with dust,
   with k = 2 one filled with light. -/
namespace Expand
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame
open Light hiding ray

/-- Nine numbers for the place and time: the amount φ of the matter, the rate
    of expansion H, three numbers for the place, how far things are thinned
    out, the two coordinates of a hand of a clock, and the square root of the
    size of the universe. The second, the sixth and the last are positive. -/
abbrev Place := Reading 9 {1, 5, 8}
abbrev Fun := Fn 9 {1, 5, 8}
theorem growing (x : Place) : 0 < x.z 1 := x.pos 1 (by simp)
theorem thin (x : Place) : 0 < x.z 5 := x.pos 5 (by simp)
theorem size (x : Place) : 0 < x.z 8 := x.pos 8 (by simp)

variable (k m : ℝ)

/-- The rate of expansion. -/
noncomputable abbrev H : Fun := z 1
/-- The part of a direction along the time of the universe, and the parts along
    its three axes of space. -/
noncomputable def now (Y : Fin 2 → Fin 2 → Fun) : Fun := num (1 / 2) * (Y 0 0 + Y 1 1)
noncomputable def along (Y : Fin 2 → Fin 2 → Fun) : Fin 3 → Fun
  | 0 => num (1 / 2) * (Y 0 1 + Y 1 0)
  | 1 => num (Complex.I / 2) * (Y 0 1 - Y 1 0)
  | 2 => num (1 / 2) * (Y 0 0 - Y 1 1)

/-- How the basis turns along a direction. -/
noncomputable def om (Y : Fin 2 → Fin 2 → Fun) : Fin 2 → Fin 2 → Fun
  | 0, 0 => -(num (1 / 2) * H * along Y 2)
  | 0, 1 => -(num (1 / 2) * H * Y 0 1)
  | 1, 0 => -(num (1 / 2) * H * Y 1 0)
  | 1, 1 => num (1 / 2) * H * along Y 2
/-- The conjugate of the same. -/
noncomputable def om' (Y : Fin 2 → Fin 2 → Fun) : Fin 2 → Fin 2 → Fun
  | 0, 0 => -(num (1 / 2) * H * along Y 2)
  | 0, 1 => -(num (1 / 2) * H * Y 1 0)
  | 1, 0 => -(num (1 / 2) * H * Y 0 1)
  | 1, 1 => num (1 / 2) * H * along Y 2

/-- The velocities of the interacting constraint for the direction v. -/
noncomputable def go (v : Fin 4 → ℝ) : Name 9 → Fun
  | .inl 0 => H * now (X v)
  | .inl 1 => -(num k * (H * H) * now (X v))
  | .inl 2 => along (X v) 0 + H * now (X v) * z 2
  | .inl 3 => along (X v) 1 + H * now (X v) * z 3
  | .inl 4 => along (X v) 2 + H * now (X v) * z 4
  | .inl 5 => -(num (3 / 2) * H * now (X v) * z 5)
  | .inl 6 => num m * now (X v) * z 7
  | .inl 7 => -(num m * now (X v) * z 6)
  | .inl 8 => num (1 / 2) * H * now (X v) * z 8
  | .inr (.inl (a, b)) => om (X v) a 0 * u 0 b + om (X v) a 1 * u 1 b
  | .inr (.inr (a, b)) => om' (X v) a 0 * w 0 b + om' (X v) a 1 * w 1 b

theorem nine {Q : Fin 9 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) (h5 : Q 5) (h6 : Q 6) (h7 : Q 7)
    (h8 : Q 8) (i : Fin 9) : Q i := by
  fin_cases i <;> assumption
theorem three {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (i : Fin 3) : Q i := by
  fin_cases i <;> assumption

theorem look_now (x : Place) (v : Fin 4 → ℝ) : star (look x (now (X v))) = look x (now (X v)) := by
  simp only [now, map_add, map_mul, look_num, star_mul', star_add, look_X, star_one_half]
theorem look_along (x : Place) (v : Fin 4 → ℝ) : ∀ i, star (look x (along (X v) i)) = look x (along (X v) i) := by
  refine three ?_ ?_ ?_ <;>
    simp only [along, map_add, map_sub, map_mul, look_num, star_mul', star_add, star_sub, look_X, star_one_half, star_I_half] <;> ring

theorem look_om (x : Place) (v : Fin 4 → ℝ) : ∀ a b, look x (om' (X v) a b) = star (look x (om (X v) a b)) := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om, om', map_neg, map_mul, look_num, look_z, star_neg, star_mul', look_X, look_along, star_one_half, star_real]

theorem star_three : star (3 / 2 : ℂ) = 3 / 2 := by simp

theorem go_tangent (v : Fin 4 → ℝ) : Tangent (go k m v) := by
  refine tangent_of (fun x => nine ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun x => ⟨look x (om (X v) 0 0), look x (om (X v) 0 1),
    look x (om (X v) 1 0), fun j => ⟨?_, ?_⟩⟩) fun x a b => ?_
  iterate 9
    · simp only [go, map_add, map_neg, map_mul, look_num, look_z, star_add, star_neg, star_mul', look_now, look_along,
        star_one_half, star_three, star_real]
  · simp only [go, map_add, map_mul, look_u]
  · have : om (X v) 1 1 = - om (X v) 0 0 := by simp only [om, neg_neg]
    simp only [go, map_add, map_mul, map_neg, look_u, this]; ring
  · simp only [go, map_add, map_mul, look_u, look_w, look_om, star_add, star_mul']

/-- The interacting constraint for the direction v. -/
noncomputable def P (v : Fin 4 → ℝ) : Derivation ℂ Fun Fun := (go_tangent k m v).make.choose
theorem P_co (v : Fin 4 → ℝ) (i : Name 9) : P k m v (co i) = go k m v i := (go_tangent k m v).make.choose_spec i
theorem P_u (v : Fin 4 → ℝ) (a b : Fin 2) : P k m v (u a b) = om (X v) a 0 * u 0 b + om (X v) a 1 * u 1 b := by
  rw [u_co, P_co]; rfl
theorem P_w (v : Fin 4 → ℝ) (a b : Fin 2) : P k m v (w a b) = om' (X v) a 0 * w 0 b + om' (X v) a 1 * w 1 b := by
  rw [w_co, P_co]; rfl
theorem P_z (v : Fin 4 → ℝ) (i : Fin 9) : P k m v (z i) = go k m v (.inl i) := by rw [z_co, P_co]

/-! ## The commutators with idle constraints -/

theorem L_now (h : Skew 3) (v : Fin 4 → ℝ) : L h (now (X v)) = now (X (h.1 v)) := by
  simp only [now, Derivation.leibniz, D_num, map_add, L_X, smul_eq_mul, mul_zero, add_zero]
theorem L_along (h : Skew 3) (v : Fin 4 → ℝ) : ∀ i, L h (along (X v) i) = along (X (h.1 v)) i := by
  refine three ?_ ?_ ?_ <;>
    simp only [along, Derivation.leibniz, D_num, map_add, map_sub, L_X, smul_eq_mul, mul_zero, add_zero]
theorem L_om (h : Skew 3) (v : Fin 4 → ℝ) : ∀ a b, L h (om (X v) a b) = om (X (h.1 v)) a b := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om, Derivation.leibniz, D_num, L_z, map_neg, L_X, L_along, smul_eq_mul, mul_zero, add_zero]
theorem L_om' (h : Skew 3) (v : Fin 4 → ℝ) : ∀ a b, L h (om' (X v) a b) = om' (X (h.1 v)) a b := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om', Derivation.leibniz, D_num, L_z, map_neg, L_X, L_along, smul_eq_mul, mul_zero, add_zero]

/-- An idle constraint turns the direction of an interacting one. -/
theorem L_P (h : Skew 3) (v : Fin 4 → ℝ) : com (L h) (P k m v) = P k m (h.1 v) := by
  refine shift_ext (nine ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun a b => ?_) fun a b => ?_
  iterate 9
    · simp only [com_apply, P_z, L_z, go, map_add, map_neg, Derivation.leibniz, D_num, L_now, L_along, smul_eq_mul, map_zero,
        mul_zero, add_zero, zero_add, sub_zero]
      try ring
  · simp only [com_apply, P_u, L_u, map_add, Derivation.leibniz, D_num, L_om, smul_eq_mul, mul_zero, zero_add]; ring
  · simp only [com_apply, P_w, L_w, map_add, Derivation.leibniz, D_num, L_om', smul_eq_mul, mul_zero, zero_add]; ring

theorem P_comb {v v1 v2 : Fin 4 → ℝ} {c1 c2 : ℝ} (e : v = c1 • v1 + c2 • v2) :
    P k m v = (c1 : ℂ) • P k m v1 + (c2 : ℂ) • P k m v2 := by
  have hn : now (X v) = num c1 * now (X v1) + num c2 * now (X v2) := by simp only [now, X_comb e]; ring
  have ha : ∀ i, along (X v) i = num c1 * along (X v1) i + num c2 * along (X v2) i := by
    refine three ?_ ?_ ?_ <;> simp only [along, X_comb e] <;> ring
  have ho : ∀ a b, om (X v) a b = num c1 * om (X v1) a b + num c2 * om (X v2) a b := by
    refine pair (pair ?_ ?_) (pair ?_ ?_) <;> simp only [om, ha, X_comb e] <;> ring
  have ho' : ∀ a b, om' (X v) a b = num c1 * om' (X v1) a b + num c2 * om' (X v2) a b := by
    refine pair (pair ?_ ?_) (pair ?_ ?_) <;> simp only [om', ha, X_comb e] <;> ring
  refine shift_ext (nine ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun a b => ?_) fun a b => ?_ <;>
    rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, Algebra.smul_def, Algebra.smul_def, num_eq, num_eq]
  iterate 9
    · simp only [P_z, go, hn, ha]; ring
  · simp only [P_u, ho]; ring
  · simp only [P_w, ho']; ring

/-- The shifts turn the basis. -/
theorem steps : Steps (P k m) (fun v => om (X v)) fun v => om' (X v) :=
  ⟨P_u k m, P_w k m, L_P k m, fun e => P_comb k m e⟩

/-! ## The commutators of two interacting constraints -/

theorem P_X (v v' : Fin 4 → ℝ) (a b : Fin 2) : P k m v (X v' a b) =
    om (X v) a 0 * X v' 0 b + om (X v) a 1 * X v' 1 b + (om' (X v) b 0 * X v' a 0 + om' (X v) b 1 * X v' a 1) :=
  (steps k m).on_X v v' a b

theorem P_now (v v' : Fin 4 → ℝ) : P k m v (now (X v')) = num (1 / 2) * (P k m v (X v' 0 0) + P k m v (X v' 1 1)) := by
  simp only [now, Derivation.leibniz, D_num, map_add, smul_eq_mul, mul_zero, add_zero]
theorem P_along (v v' : Fin 4 → ℝ) : P k m v (along (X v') 0) = num (1 / 2) * (P k m v (X v' 0 1) + P k m v (X v' 1 0)) ∧
    P k m v (along (X v') 1) = num (Complex.I / 2) * (P k m v (X v' 0 1) - P k m v (X v' 1 0)) ∧
    P k m v (along (X v') 2) = num (1 / 2) * (P k m v (X v' 0 0) - P k m v (X v' 1 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [along, Derivation.leibniz, D_num, map_add, map_sub, smul_eq_mul, mul_zero, add_zero]

/-- The clocks do not notice at which place and time the constraints act
    first. -/
theorem com_z (v v' : Fin 4 → ℝ) : ∀ i, com (P k m v) (P k m v') (z i) = 0 := by
  refine nine ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine look_ext fun x => ?_ <;>
    simp only [com_apply, P_z, go, map_add, map_sub, map_neg, Derivation.leibniz, D_num, smul_eq_mul, mul_zero, add_zero,
      P_now, P_along, P_X, map_mul, look_num, look_z, om, om', map_zero] <;>
    simp only [now, along, map_add, map_sub, map_mul, look_num] <;> ring1

/-- The interval between two directions, seen from a reading. -/
theorem inner (v v' : Fin 4 → ℝ) :
    X v 0 0 * X v' 1 1 + X v 1 1 * X v' 0 0 - X v 0 1 * X v' 1 0 - X v 1 0 * X v' 0 1 = (num (2 * form v v' : ℝ) : Fun) := by
  refine look_ext fun x => ?_
  have d := x.det
  have d' : star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := by
    have := congrArg star x.det
    simpa using this
  have f : ((2 * form v v' : ℝ) : ℂ) = pauli v 0 0 * pauli v' 1 1 + pauli v 1 1 * pauli v' 0 0 - pauli v 0 1 * pauli v' 1 0 -
      pauli v 1 0 * pauli v' 0 1 := by
    rw [form_four]
    simp only [pauli, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    linear_combination (-2 * v 2 * v' 2 : ℂ) * Complex.I_mul_I
  unfold X
  simp only [map_add, map_sub, map_mul, look_u, look_w, look_num]
  rw [f]
  linear_combination (pauli v 0 0 * pauli v' 1 1 + pauli v 1 1 * pauli v' 0 0 - pauli v 0 1 * pauli v' 1 0 -
      pauli v 1 0 * pauli v' 0 1) * ((star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0)) * d + d')

#print axioms go_tangent
#print axioms steps
#print axioms com_z
#print axioms inner
end Expand
