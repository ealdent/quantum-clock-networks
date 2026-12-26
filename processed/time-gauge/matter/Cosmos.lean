import Expand

/- The curvature of the expanding universe, seen from every reading. -/
namespace Cosmos
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Expand
open Light hiding ray

variable (k m : ℝ)

/-- The time of the universe, seen from a reading: its part along each of the
    four directions. -/
noncomputable def T (i : Fin 4) : Fun := now (X (Pi.single i 1))
/-- The interval as a function of the reading. -/
noncomputable def D (i j : Fin 4) : Fun := algebraMap ℂ Fun (d signs i j)

/-- A turn of the basis is a turn of the directions. -/
theorem roll (a c : Fin 4 → ℝ) (b : Fin 2) :
    L (wedge a c) (u 0 b : Fun) = num (1 / 4) * (((X a 0 0 * X c 1 1 - X a 0 1 * X c 1 0) - (X c 0 0 * X a 1 1 - X c 0 1 * X a 1 0)) * u 0 b +
      ((X a 0 1 * X c 0 0 - X a 0 0 * X c 0 1) - (X c 0 1 * X a 0 0 - X c 0 0 * X a 0 1)) * u 1 b) ∧
    L (wedge a c) (u 1 b : Fun) = num (1 / 4) * (((X a 1 0 * X c 1 1 - X a 1 1 * X c 1 0) - (X c 1 0 * X a 1 1 - X c 1 1 * X a 1 0)) * u 0 b +
      ((X a 1 1 * X c 0 0 - X a 1 0 * X c 0 1) - (X c 1 1 * X a 0 0 - X c 1 0 * X a 0 1)) * u 1 b) := by
  have key : ∀ (x : Place) (a c : Fin 4 → ℝ), (x.G * pauli a * x.Gᴴ) * adjugate (x.G * pauli c * x.Gᴴ) * x.G =
      x.G * (pauli a * rev c) := fun x a c => by
    have dG : adjugate x.G * x.G = 1 := by
      rw [adjugate_mul, det_fin_two, x.det, one_smul]
    have dH : x.Gᴴ * adjugate x.Gᴴ = 1 := by
      rw [mul_adjugate, det_conjTranspose, det_fin_two, x.det, star_one, one_smul]
    have dp : adjugate (pauli c) = rev c := by
      rw [pauli_her, adjugate_fin_two]
      apply eight <;> simp [her, rev, ver]
    rw [adjugate_mul_distrib, adjugate_mul_distrib, dp]
    calc _ = x.G * pauli a * (x.Gᴴ * adjugate x.Gᴴ) * rev c * (adjugate x.G * x.G) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [dG, dH]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have ent : ∀ (x : Place) (v : Fin 4 → ℝ), x.G * pauli v * x.Gᴴ = of fun i j => look x (X v i j) := fun x v => by
    ext i j
    unfold X
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_add, map_mul, look_u, look_w, look_num, of_apply]; ring
  have g : ∀ (x : Place) i, look x (L (wedge a c) (u i b)) = 1 / 4 * ((x.G * pauli a * x.Gᴴ) * adjugate (x.G * pauli c * x.Gᴴ) * x.G -
      (x.G * pauli c * x.Gᴴ) * adjugate (x.G * pauli a * x.Gᴴ) * x.G) i b := fun x i => by
    rw [key, key, ← Matrix.mul_sub, ← gen_wedge, L_u]
    simp only [map_add, map_mul, look_u, look_num, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  refine ⟨look_ext fun x => ?_, look_ext fun x => ?_⟩ <;> rw [g, ent, ent] <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, map_add, map_sub, map_mul, look_num, look_u] <;> ring

/-- The time of the universe has length one, and it is seen from every
    reading. -/
theorem whole (a b : Fin 2) : ∑ i, sg Fun signs i * (T i * X (Pi.single i 1) a b) = if a = b then 1 else 0 := by
  have s0 : signs 0 = 1 := by simp [signs, show Light.sign 3 0 = 1 from rfl]
  have s1 : signs 1 = -1 := by simp [signs, show Light.sign 3 1 = -1 from rfl]
  have s2 : signs 2 = -1 := by simp [signs, show Light.sign 3 2 = -1 from rfl]
  have s3 : signs 3 = -1 := by simp [signs, show Light.sign 3 3 = -1 from rfl]
  refine look_ext fun x => ?_
  have d := x.det
  have d' : star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := by
    have := congrArg star x.det
    simpa using this
  have p : ∀ i, pauli (Pi.single i 1) 0 0 = ![1, 0, 0, 1] i ∧ pauli (Pi.single i 1) 0 1 = ![0, 1, -Complex.I, 0] i ∧
      pauli (Pi.single i 1) 1 0 = ![0, 1, Complex.I, 0] i ∧ pauli (Pi.single i 1) 1 1 = ![1, 0, 0, -1] i := fun i => by
    fin_cases i <;> simp [pauli]
  have sq : ∀ i, look x (sg Fun signs i) = signs i := fun i => AlgHom.commutes _ _
  rw [map_sum]
  simp only [T, now, X, map_add, map_mul, look_u, look_w, look_num, (p _).1, (p _).2.1, (p _).2.2.1, (p _).2.2.2, sq,
    Fin.sum_univ_four, s0, s1, s2, s3, Matrix.cons_val]
  have dd := congrArg₂ (· * ·) d d'
  simp only [mul_one] at dd
  fin_cases a <;> fin_cases b <;> simp <;> simp only [← Complex.star_def] <;> ring_nf <;> simp only [Complex.I_sq] <;>
    first | ring1 | linear_combination dd

theorem sq (i : Fin 4) : sg Fun signs i * sg Fun signs i = 1 := by unfold sg; rw [← map_mul, unit, map_one]
theorem D_eq (i j : Fin 4) : D i j = if i = j then sg Fun signs i else 0 := by
  unfold D d δ sg
  by_cases h : i = j
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero, map_zero]

/-- The numbers of the curvature. The first part is that of a universe that
    expands at a constant rate H. The second part has the direction of time. -/
noncomputable def r (i j a c : Fin 4) : Fun := H * H * (D i a * D j c - D i c * D j a) -
  num k * (H * H) * (T i * (T a * D j c - T c * D j a) - T j * (T a * D i c - T c * D i a))

/-- What a sum over planes does. -/
theorem planes {F : Fin 4 → Fin 4 → Fun} (hF : ∀ a c, F a c = - F c a) (x : Fin 4 → Fun) (j : Fin 4) :
    ∑ a, ∑ c, sg Fun signs a * sg Fun signs c * (x a * D j c - x c * D j a) * F a c = 2 * ∑ a, sg Fun signs a * x a * F a j := by
  have one : ∑ a, ∑ c, sg Fun signs a * sg Fun signs c * (x a * D j c) * F a c = ∑ a, sg Fun signs a * x a * F a j :=
    sum_congr rfl fun a _ => by
      rw [sum_eq_single j (fun c _ h => by rw [D_eq, if_neg (Ne.symm h)]; ring) (by simp), D_eq, if_pos rfl]
      linear_combination (sg Fun signs a * x a * F a j) * sq j
  have two : ∑ a, ∑ c, sg Fun signs a * sg Fun signs c * (x c * D j a) * F a c = - ∑ a, sg Fun signs a * x a * F a j := by
    rw [sum_comm, ← one, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by rw [hF c a]; ring
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [one, two]; ring

theorem mix_r (i j : Fin 4) (f : Fun) : mix l (fun a c => sg Fun signs a * sg Fun signs c * r k i j a c) f =
    H * H * l i j f - num k * (H * H) * (T i * ∑ a, sg Fun signs a * T a * l a j f - T j * ∑ a, sg Fun signs a * T a * l a i f) := by
  have hF : ∀ a c, l a c f = - l c a f := fun a c => by rw [l_anti a c, Derivation.neg_apply]
  have h0 := planes hF (D i) j
  have h1 := planes hF T j
  have h2 := planes hF T i
  have pick : ∑ a, sg Fun signs a * D i a * l a j f = l i j f := by
    rw [sum_eq_single i (fun a _ h => by rw [D_eq, if_neg (Ne.symm h)]; ring) (by simp), D_eq, if_pos rfl, sq, one_mul]
  rw [pick] at h0
  have half := two (K := ℂ) (B := Fun)
  rw [mix_apply]
  have e : ∀ a c, sg Fun signs a * sg Fun signs c * r k i j a c * l a c f =
      H * H * (sg Fun signs a * sg Fun signs c * (D i a * D j c - D i c * D j a) * l a c f) -
        num k * (H * H) * (T i * (sg Fun signs a * sg Fun signs c * (T a * D j c - T c * D j a) * l a c f) -
          T j * (sg Fun signs a * sg Fun signs c * (T a * D i c - T c * D i a) * l a c f)) := fun a c => by
    unfold r; ring
  simp only [e, sum_sub_distrib, ← mul_sum]
  rw [h0, h1, h2]
  linear_combination (H * H * l i j f - num k * (H * H) * (T i * ∑ a, sg Fun signs a * T a * l a j f -
    T j * ∑ a, sg Fun signs a * T a * l a i f)) * half

theorem spin_wedge (i j : Fin 4) : spin i j = wedge (Pi.single i 1) (Pi.single j 1) := by
  refine Subtype.ext (LinearMap.ext fun v => funext fun q => ?_)
  rw [wedge_apply, form_single, form_single]
  show Table.turn _ i j v q = _
  simp only [Table.turn, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, δ]; ring

/-- The changes of velocity along the time of the universe. -/
theorem shear (j : Fin 4) (b : Fin 2) :
    ∑ a, sg Fun signs a * T a * l a j (u 0 b) = num (1 / 4) * ((X (Pi.single j 1) 1 1 - X (Pi.single j 1) 0 0) * u 0 b -
      2 * X (Pi.single j 1) 0 1 * u 1 b) ∧
    ∑ a, sg Fun signs a * T a * l a j (u 1 b) = num (1 / 4) * ((X (Pi.single j 1) 0 0 - X (Pi.single j 1) 1 1) * u 1 b -
      2 * X (Pi.single j 1) 1 0 * u 0 b) := by
  have w0 := whole 0 0; have w1 := whole 0 1; have w2 := whole 1 0; have w3 := whole 1 1
  simp only [Fin.sum_univ_four, if_true, show ((0 : Fin 2) = 1) = False from by simp, show ((1 : Fin 2) = 0) = False from by simp,
    if_false] at w0 w1 w2 w3
  simp only [l, spin_wedge, (roll _ _ _).1, (roll _ _ _).2, Fin.sum_univ_four]
  constructor
  · linear_combination num (1 / 4) * ((X (Pi.single j 1) 1 1 * u 0 b - 2 * X (Pi.single j 1) 0 1 * u 1 b) * w0 +
      (2 * X (Pi.single j 1) 0 0 * u 1 b - X (Pi.single j 1) 1 0 * u 0 b) * w1 +
        X (Pi.single j 1) 0 1 * u 0 b * w2 - X (Pi.single j 1) 0 0 * u 0 b * w3)
  · linear_combination num (1 / 4) * ((X (Pi.single j 1) 0 0 * u 1 b - 2 * X (Pi.single j 1) 1 0 * u 0 b) * w3 +
      (2 * X (Pi.single j 1) 1 1 * u 0 b - X (Pi.single j 1) 0 1 * u 1 b) * w2 +
        X (Pi.single j 1) 1 0 * u 1 b * w1 - X (Pi.single j 1) 1 1 * u 1 b * w0)

/-- The interacting constraints. -/
noncomputable def p (i : Fin 4) : Derivation ℂ Fun Fun := P k m (Pi.single i 1)

theorem bend_u (i j : Fin 4) : ∀ a b, com (p k m i) (p k m j) (u a b) =
    mix l (fun a c => sg Fun signs a * sg Fun signs c * r k i j a c) (u a b) := by
  intro a b
  revert a
  refine pair ?_ ?_ <;> rw [mix_r] <;> simp only [(shear _ _).1, (shear _ _).2] <;> unfold p <;> rw [(steps k m).com_u, l, spin_wedge]
  · rw [(roll _ _ _).1]
    refine look_ext fun x => ?_
    simp only [turned, om, Derivation.leibniz, D_num, P_z, go, P_along, P_X, om', map_add, map_sub, map_neg, map_mul,
      smul_eq_mul, mul_zero, add_zero, look_num, look_z, T]
    simp only [now, along, map_add, map_sub, map_mul, look_num, map_ofNat]
    ring1
  · rw [(roll _ _ _).2]
    refine look_ext fun x => ?_
    simp only [turned, om, Derivation.leibniz, D_num, P_z, go, P_along, P_X, om', map_add, map_sub, map_neg, map_mul,
      smul_eq_mul, mul_zero, add_zero, look_num, look_z, T]
    simp only [now, along, map_add, map_sub, map_mul, look_num, map_ofNat]
    ring1

/-! ## The universe -/

theorem conjugate : Conjugate bar (p k m) l where
  num c := look_ext fun x => by rw [look_bar, AlgHom.commutes, AlgHom.commutes]; rfl
  back b := look_ext fun x => by rw [look_bar, look_bar, star_star]
  steps i b := (go_tangent k m _).bar (P_co k m _) b
  spins i j b := (turn_tangent _).bar (L_co _) b
  values b h := look_ext fun x => (h (look x) (look_bar x)).trans (map_zero _).symm

theorem real_T (i : Fin 4) : bar (T i) = T i := look_ext fun x => by rw [look_bar]; exact look_now x _
theorem real_num (c : ℝ) : bar (num c : Fun) = num c := look_ext fun x => by rw [look_bar, look_num, star_real]
theorem real_H : bar H = H := look_ext fun x => by rw [look_bar, look_z, star_real]
theorem real_sg (i : Fin 4) : bar (sg Fun signs i) = sg Fun signs i := look_ext fun x => by
  rw [look_bar, show look x (sg Fun signs i) = signs i from AlgHom.commutes _ _]; simp [signs]
theorem real_D (i j : Fin 4) : bar (D i j) = D i j := by rw [D_eq]; split_ifs; exacts [real_sg i, map_zero _]
theorem real_r (i j a c : Fin 4) : bar (r k i j a c) = r k i j a c := by
  simp only [r, map_sub, map_mul, real_H, real_D, real_T, real_num]

theorem bend (i j : Fin 4) : com (p k m i) (p k m j) = mix l fun a c => sg Fun signs a * sg Fun signs c * r k i j a c := by
  have S := conjugate k m
  have hu := bend_u k m i j
  refine shift_ext (fun q => ?_) hu fun a b => ?_
  · rw [show com (p k m i) (p k m j) (z q) = 0 from com_z k m _ _ q, mix_r]
    simp only [l, L_z, mul_zero, sum_const_zero, sub_zero]
  · have e : (w a b : Fun) = bar (u a b) := look_ext fun x => by rw [look_bar, look_w, look_u]
    have h1 : com (p k m i) (p k m j) (bar (u a b)) = bar (com (p k m i) (p k m j) (u a b)) := by
      rw [com_apply, com_apply, S.steps, S.steps, S.steps, S.steps, map_sub]
    have h2 : bar (mix l (fun a c => sg Fun signs a * sg Fun signs c * r k i j a c) (u a b)) =
        mix l (fun a c => sg Fun signs a * sg Fun signs c * r k i j a c) (bar (u a b)) := by
      rw [mix_apply, mix_apply, map_mul, S.num, map_sum]
      congr 1
      · simp
      · refine sum_congr rfl fun a _ => ?_
        rw [map_sum]
        exact sum_congr rfl fun c _ => by rw [map_mul, map_mul, map_mul, real_sg, real_sg, real_r, S.spins]
    rw [e, h1, hu, h2]

theorem no_zero {b : Fun} (h : H * b = 0) : b = 0 := look_ext fun x => by
  have := congrArg (look x) h
  rw [map_mul, look_z, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr (growing x).ne')

/-- Different constraints shift the readings differently. -/
theorem free (f : Fin 4 → Fun) (V : Fin 4 → Fin 4 → Fun) (hV : ∀ a c, V a c = - V c a) (h : ∑ i, f i • p k m i + mix l V = 0) :
    (∀ i, f i = 0) ∧ ∀ a c, V a c = 0 := by
  have hz : ∀ q, ∑ i, f i * p k m i (z q) = 0 := fun q => by
    have := DFunLike.congr_fun h (z q)
    rwa [Derivation.add_apply, Bend.sum_apply', mix_z hV, add_zero] at this
  let F : Fin 2 → Fin 2 → Fun := fun a b => ∑ i, f i * X (Pi.single i 1) a b
  have hn : now F = 0 := no_zero (by
    rw [← hz 0]
    simp only [p, P_z, go, now, F, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring)
  have ha : ∀ q, along F q = 0 := by
    have : ∀ (q : Fin 9) (n : Fin 3), (∀ v, go k m v (.inl q) = along (X v) n + H * now (X v) * z q) → along F n = 0 :=
      fun q n e => by
        have h2 : along F n + H * now F * z q = 0 := by
          rw [← hz q]
          simp only [p, P_z, e]
          fin_cases n <;> simp only [along, now, F, ← sum_add_distrib, ← sum_sub_distrib, mul_sum, sum_mul] <;>
            exact sum_congr rfl fun i _ => by ring
        rwa [hn, mul_zero, zero_mul, add_zero] at h2
    exact three (this 2 0 fun _ => rfl) (this 3 1 fun _ => rfl) (this 4 2 fun _ => rfl)
  have I2 := Complex.I_mul_I
  have four : ∀ a b, F a b = 0 := by
    have v : ∀ x, look x (F 0 0) + look x (F 1 1) = 0 ∧ look x (F 0 0) - look x (F 1 1) = 0 ∧
        look x (F 0 1) + look x (F 1 0) = 0 ∧ look x (F 0 1) - look x (F 1 0) = 0 := fun x => by
      have h0 := congrArg (look x) hn
      have h1 := congrArg (look x) (ha 0)
      have h2 := congrArg (look x) (ha 1)
      have h3 := congrArg (look x) (ha 2)
      simp only [now, along, map_mul, map_add, map_sub, look_num, map_zero] at h0 h1 h2 h3
      exact ⟨by linear_combination 2 * h0, by linear_combination 2 * h3, by linear_combination 2 * h1,
        by linear_combination -2 * Complex.I * h2 + (look x (F 0 1) - look x (F 1 0)) * I2⟩
    refine pair (pair ?_ ?_) (pair ?_ ?_) <;> refine look_ext fun x => ?_ <;> obtain ⟨h0, h1, h2, h3⟩ := v x <;> rw [map_zero]
    · linear_combination (1 / 2) * (h0 + h1)
    · linear_combination (1 / 2) * (h2 + h3)
    · linear_combination (1 / 2) * (h2 - h3)
    · linear_combination (1 / 2) * (h0 - h1)
  have fz : ∀ i, f i = 0 := no_motion four
  refine ⟨fz, still_zero hV ?_⟩
  rw [← h]
  simp [fz]

/-- **The clocks of this universe.** -/
theorem curved : Curved signs (p k m) l (r k) where
  clocks :=
    { unit := unit
      anti := l_anti
      turn := (steps k m).idle
      table := spin_spin
      free := free k m
      shut := fun i j => ⟨0, _, by simpa using bend k m i j⟩ }
  last i j a c := by unfold r; ring
  bend := bend k m

#print axioms roll
#print axioms whole
#print axioms mix_r
#print axioms bend_u
#print axioms free
#print axioms conjugate
#print axioms curved
end Cosmos
