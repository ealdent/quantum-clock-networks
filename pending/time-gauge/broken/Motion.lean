import Frame
import Sign

/- The shifts of the readings in a spacetime of negative curvature with a wave
   of constant strength ε, and their commutators. Kaigorodov found this
   spacetime (α = 5/2). -/
namespace Motion
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame
open Light hiding ray

/-- Five numbers for the place and time. The second is positive. -/
abbrev Place := Reading 5 {1}
abbrev Fun := Fn 5 {1}
theorem up (x : Place) : 0 < x.z 1 := x.pos 1 (by simp)

variable (α ε : ℝ)

/-- Two parts of a direction across the wave. -/
noncomputable def ex (Y : Fin 2 → Fin 2 → Fun) : Fun := num (1 / 2) * (Y 0 1 + Y 1 0)
noncomputable def ey (Y : Fin 2 → Fin 2 → Fun) : Fun := num (Complex.I / 2) * (Y 0 1 - Y 1 0)

/-- How the basis turns along a direction. -/
noncomputable def om (Y : Fin 2 → Fin 2 → Fun) : Fin 2 → Fin 2 → Fun
  | 0, 0 => -(num ((α - 1) / 2) * ex Y + num (Complex.I / 2) * ey Y)
  | 0, 1 => num (1 / 2) * (Y 0 0 + num ε * Y 1 1)
  | 1, 0 => num (1 / 2) * Y 1 1
  | 1, 1 => num ((α - 1) / 2) * ex Y + num (Complex.I / 2) * ey Y
/-- The conjugate of the same. -/
noncomputable def om' (Y : Fin 2 → Fin 2 → Fun) : Fin 2 → Fin 2 → Fun
  | 0, 0 => -(num ((α - 1) / 2) * ex Y - num (Complex.I / 2) * ey Y)
  | 0, 1 => num (1 / 2) * (Y 0 0 + num ε * Y 1 1)
  | 1, 0 => num (1 / 2) * Y 1 1
  | 1, 1 => num ((α - 1) / 2) * ex Y - num (Complex.I / 2) * ey Y

/-- The velocities of the interacting constraint for the direction v. -/
noncomputable def go (v : Fin 4 → ℝ) : Name 5 → Fun
  | .inl 0 => ex (X v)
  | .inl 1 => -(num (α / 2) * ex (X v) * z 1)
  | .inl 2 => X v 0 0 - ex (X v) * (num α * z 2 + num ε * z 3)
  | .inl 3 => X v 1 1 - ex (X v) * (num (2 - α) * z 3)
  | .inl 4 => ey (X v) - ex (X v) * z 4
  | .inr (.inl (a, b)) => om α ε (X v) a 0 * u 0 b + om α ε (X v) a 1 * u 1 b
  | .inr (.inr (a, b)) => om' α ε (X v) a 0 * w 0 b + om' α ε (X v) a 1 * w 1 b

theorem five {Q : Fin 5 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) (i : Fin 5) : Q i := by
  fin_cases i <;> assumption
theorem look_ex (v : Fin 4 → ℝ) : star (look x (ex (X v))) = look x (ex (X v)) := by
  have half : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [ex, map_add, map_mul, look_num, star_mul', star_add, look_X, half]; ring
theorem look_ey (v : Fin 4 → ℝ) : star (look x (ey (X v))) = look x (ey (X v)) := by
  have half : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by simp; ring
  simp only [ey, map_sub, map_mul, look_num, star_mul', star_sub, look_X, half]; ring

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

/-- The interacting constraint for the direction v. -/
noncomputable def P (v : Fin 4 → ℝ) : Derivation ℂ Fun Fun := (go_tangent α ε v).make.choose
theorem P_co (v : Fin 4 → ℝ) (m : Name 5) : P α ε v (co m) = go α ε v m := (go_tangent α ε v).make.choose_spec m
theorem P_u (v : Fin 4 → ℝ) (a b : Fin 2) :
    P α ε v (u a b) = om α ε (X v) a 0 * u 0 b + om α ε (X v) a 1 * u 1 b := by rw [u_co, P_co]; rfl
theorem P_w (v : Fin 4 → ℝ) (a b : Fin 2) :
    P α ε v (w a b) = om' α ε (X v) a 0 * w 0 b + om' α ε (X v) a 1 * w 1 b := by rw [w_co, P_co]; rfl
theorem P_z (v : Fin 4 → ℝ) (i : Fin 5) : P α ε v (z i) = go α ε v (.inl i) := by rw [z_co, P_co]

attribute [irreducible] ex ey om om'

/-! ## The commutators with idle constraints -/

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
      simp only [go, Frame.turn, map_add, map_sub, map_neg, Derivation.leibniz, D_num, L_X, L_z, L_ex, L_ey, smul_eq_mul, map_zero,
        mul_zero, add_zero, zero_add, sub_zero] <;> ring
  · simp only [go, Frame.turn, map_add, Derivation.leibniz, D_num, L_om, L_u, P_u, smul_eq_mul, mul_zero, zero_add]; ring
  · simp only [go, Frame.turn, map_add, Derivation.leibniz, D_num, L_om', L_w, P_w, smul_eq_mul, mul_zero, zero_add]; ring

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

/-- The shifts turn the basis. -/
theorem steps : Steps (P α ε) (fun v => om α ε (X v)) fun v => om' α ε (X v) :=
  ⟨P_u α ε, P_w α ε, L_P α ε, fun e => P_comb α ε e⟩

/-! ## The commutators of two interacting constraints -/

theorem P_X (v v' : Fin 4 → ℝ) (a b : Fin 2) : P α ε v (X v' a b) =
    om α ε (X v) a 0 * X v' 0 b + om α ε (X v) a 1 * X v' 1 b +
      (om' α ε (X v) b 0 * X v' a 0 + om' α ε (X v) b 1 * X v' a 1) := (steps α ε).on_X v v' a b

theorem om_trace (Y : Fin 2 → Fin 2 → Fun) : om α ε Y 1 1 = - om α ε Y 0 0 := by simp only [om, neg_neg]
theorem om'_trace (Y : Fin 2 → Fin 2 → Fun) : om' α ε Y 1 1 = - om' α ε Y 0 0 := by simp only [om', neg_neg]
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

#print axioms L_P
#print axioms steps
#print axioms com_z
end Motion
