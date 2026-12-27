import Swing

/- All ten constraints with interactions that vary with the time of the
   universe. Their strength has to follow the expansion. -/
namespace Tied
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Expand Cosmos One Swing
open Light hiding ray

variable {k m : ℝ}

/-- Every direction is a sum of the four. -/
theorem parts {F : (Fin 4 → ℝ) → Fun} (h : ∀ v v1 v2 (c1 c2 : ℝ), v = c1 • v1 + c2 • v2 → F v = num c1 * F v1 + num c2 * F v2)
    (v : Fin 4 → ℝ) : F v = ∑ i, num (v i) * F (Pi.single i 1) := by
  have o : (num ((1 : ℝ) : ℂ) : Fun) = 1 := by rw [Complex.ofReal_one]; exact look_ext fun x => by rw [look_num, map_one]
  rw [h v _ _ 1 (v 3) ((axes v).trans (by rw [one_smul])), h _ _ _ 1 (v 2) (by rw [one_smul]), h _ _ _ (v 0) (v 1) rfl,
    Fin.sum_univ_four, o, one_mul, one_mul]

theorem P_parts (v : Fin 4 → ℝ) (f : Fun) : P k m v f = ∑ i, num (v i) * p k m i f :=
  parts (F := fun v => P k m v f) (fun v v1 v2 c1 c2 e => by
    show P k m v f = _
    rw [P_comb k m e, Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, Algebra.smul_def, Algebra.smul_def,
      num_eq, num_eq]) v
theorem now_parts (v : Fin 4 → ℝ) : now (X v) = ∑ i, num (v i) * T i :=
  parts (F := fun v => now (X v)) (fun v v1 v2 c1 c2 e => by simp only [now, X_comb e]; ring) v

theorem com_parts (v w : Fin 4 → ℝ) (f : Fun) :
    com (P k m v) (P k m w) f = ∑ i, ∑ j, num (v i) * num (w j) * com (p k m i) (p k m j) f := by
  rw [com_apply, P_parts w f, P_parts v f, map_sum, map_sum]
  simp only [Derivation.leibniz, D_num, smul_eq_mul, mul_zero, add_zero, com_apply]
  have e1 : ∑ j, num (w j) * P k m v (p k m j f) = ∑ i, ∑ j, num (v i) * num (w j) * p k m i (p k m j f) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [P_parts, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, num (v i) * P k m w (p k m i f) = ∑ i, ∑ j, num (v i) * num (w j) * p k m j (p k m i f) := by
    refine sum_congr rfl fun i _ => ?_
    rw [P_parts, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1, e2, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The curvature between two directions at right angles to the time of the
    universe. -/
theorem flat (v w : Fin 4 → ℝ) (x : Place) (hv : look x (now (X v)) = 0) (hw : look x (now (X w)) = 0) (f : Fun) :
    look x (com (P k m v) (P k m w) f) = look x (H * H * ∑ i, ∑ j, num (v i) * num (w j) * l i j f) := by
  let s : Fin 4 → Fun := fun j => ∑ a, sg Fun signs a * T a * l a j f
  have e : com (P k m v) (P k m w) f = H * H * ∑ i, ∑ j, num (v i) * num (w j) * l i j f -
      num k * (H * H) * (now (X v) * ∑ j, num (w j) * s j - now (X w) * ∑ i, num (v i) * s i) := by
    rw [com_parts, now_parts v, now_parts w]
    have : ∀ i j, num (v i) * num (w j) * com (p k m i) (p k m j) f = H * H * (num (v i) * num (w j) * l i j f) -
        num k * (H * H) * ((num (v i) * T i) * (num (w j) * s j) - (num (w j) * T j) * (num (v i) * s i)) := fun i j => by
      rw [bend, mix_r]; ring
    simp only [this, sum_sub_distrib, ← mul_sum, sum_mul_sum]
    congr 3
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [mul_sum]
  rw [e, map_sub, map_mul _ (num k * (H * H)), map_sub, map_mul _ (now (X v)), map_mul _ (now (X w)), hv, hw]
  ring

/-- Two directions of space at a reading. -/
theorem space (x : Place) : ∃ v w : Fin 4 → ℝ, look x (now (X v)) = 0 ∧ look x (now (X w)) = 0 ∧
    (pauli w * rev v - pauli v * rev w) * (pauli w * rev v - pauli v * rev w) = (-4 : ℂ) • 1 ∧
      (rev w * pauli v - rev v * pauli w) * (rev w * pauli v - rev v * pauli w) = (-4 : ℂ) • 1 := by
  have d := x.det
  have d' : star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := by
    have := congrArg star x.det
    simpa using this
  let J : Matrix (Fin 2) (Fin 2) ℂ := adjugate x.G
  have GJ : x.G * J = 1 := by rw [mul_adjugate, det_fin_two, d, one_smul]
  have JG : J * x.G = 1 := by rw [adjugate_mul, det_fin_two, d, one_smul]
  have GJ' : Jᴴ * x.Gᴴ = 1 := by rw [← conjTranspose_mul, GJ, conjTranspose_one]
  have JG' : x.Gᴴ * Jᴴ = 1 := by rw [← conjTranspose_mul, JG, conjTranspose_one]
  have on : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian → ∃ v, pauli v = J * M * Jᴴ := fun M h =>
    pauli_onto _ (by
      show (J * M * Jᴴ)ᴴ = _
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc])
  have adj : ∀ (v : Fin 4 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), pauli v = J * M * Jᴴ → rev v = x.Gᴴ * adjugate M * x.G := fun v M h => by
    have dp : rev v = adjugate (pauli v) := by
      rw [pauli_her, adjugate_fin_two]
      apply eight <;> simp [her, rev, ver]
    have aJ : adjugate J = x.G := by
      calc adjugate J = adjugate J * (J * x.G) := by rw [JG, Matrix.mul_one]
        _ = (adjugate J * J) * x.G := by rw [Matrix.mul_assoc]
        _ = x.G := by rw [adjugate_mul, det_adjugate, det_fin_two, d]; simp
    have aJ' : adjugate Jᴴ = x.Gᴴ := by
      calc adjugate Jᴴ = (x.Gᴴ * Jᴴ) * adjugate Jᴴ := by rw [JG', Matrix.one_mul]
        _ = x.Gᴴ * (Jᴴ * adjugate Jᴴ) := by rw [Matrix.mul_assoc]
        _ = x.Gᴴ := by rw [mul_adjugate, det_conjTranspose, det_adjugate, det_fin_two, d]; simp
    rw [dp, h, adjugate_mul_distrib, adjugate_mul_distrib, aJ, aJ', Matrix.mul_assoc]
  have rest : ∀ (v : Fin 4 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), pauli v = J * M * Jᴴ → M 0 0 + M 1 1 = 0 → look x (now (X v)) = 0 :=
    fun v M h t => by
      have ent : x.G * pauli v * x.Gᴴ = of fun i j => look x (X v i j) := by
        ext i j
        unfold X
        simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_add, map_mul, look_u, look_w, look_num, of_apply]; ring
      have e : x.G * pauli v * x.Gᴴ = M := by
        rw [h]
        calc _ = (x.G * J) * M * (Jᴴ * x.Gᴴ) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [GJ, GJ', Matrix.one_mul, Matrix.mul_one]
      have e0 := congrFun (congrFun (ent.symm.trans e) 0) 0
      have e1 := congrFun (congrFun (ent.symm.trans e) 1) 1
      simp only [of_apply] at e0 e1
      simp only [now, map_mul, map_add]
      rw [e0, e1, t, mul_zero]
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let b : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  obtain ⟨v, hv⟩ := on a (by ext i j; fin_cases i <;> fin_cases j <;> simp [a])
  obtain ⟨w, hw⟩ := on b (by ext i j; fin_cases i <;> fin_cases j <;> simp [b])
  refine ⟨v, w, rest v a hv (by simp [a]), rest w b hw (by simp [b]), ?_, ?_⟩
  · have K : pauli w * rev v - pauli v * rev w = J * (b * adjugate a - a * adjugate b) * x.G := by
      rw [adj v a hv, adj w b hw, hv, hw]
      calc _ = J * b * (Jᴴ * x.Gᴴ) * adjugate a * x.G - J * a * (Jᴴ * x.Gᴴ) * adjugate b * x.G := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [GJ']; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
    have s : (b * adjugate a - a * adjugate b) * (b * adjugate a - a * adjugate b) = (-4 : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp
    rw [K]
    calc _ = J * (b * adjugate a - a * adjugate b) * (x.G * J) * (b * adjugate a - a * adjugate b) * x.G := by simp only [Matrix.mul_assoc]
      _ = J * ((b * adjugate a - a * adjugate b) * (b * adjugate a - a * adjugate b)) * x.G := by
        rw [GJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, JG]
  · have K : rev w * pauli v - rev v * pauli w = x.Gᴴ * (adjugate b * a - adjugate a * b) * Jᴴ := by
      rw [adj v a hv, adj w b hw, hv, hw]
      calc _ = x.Gᴴ * adjugate b * (x.G * J) * a * Jᴴ - x.Gᴴ * adjugate a * (x.G * J) * b * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [GJ]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
    have s : (adjugate b * a - adjugate a * b) * (adjugate b * a - adjugate a * b) = (-4 : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp
    rw [K]
    calc _ = x.Gᴴ * (adjugate b * a - adjugate a * b) * (Jᴴ * x.Gᴴ) * (adjugate b * a - adjugate a * b) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = x.Gᴴ * ((adjugate b * a - adjugate a * b) * (adjugate b * a - adjugate a * b)) * Jᴴ := by
        rw [GJ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, JG']

theorem spread (v w : Fin 4 → ℂ) (M : Fin 4 → Fin 4 → Fin 2 → ℂ) (F : Fin 2 → ℂ) :
    ∑ i, ∑ j, v i * w j * -(1 / 4 * ∑ b, (M i j b - M j i b) * F b) =
      1 / 4 * ∑ b, ((∑ i, ∑ j, w i * v j * M i j b) - ∑ i, ∑ j, v i * w j * M i j b) * F b := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]; ring

/-- One part and the other, with the matrices U and V of the interaction. -/
theorem must (U V : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) {A B A' : Fun} {f g : Fin 2 → Fun} (hA : ∀ i, p k m i A = A' * T i)
    (h1 : ∀ i a, p k m i (f a) = A * ∑ b, num (U (Pi.single i 1) a b) * g b)
    (h2 : ∀ i a, p k m i (g a) = B * ∑ b, num (V (Pi.single i 1) a b) * f b)
    (t : ∀ i j a, l i j (f a) = -(num (1 / 4) * ∑ b, num ((U (Pi.single i 1) * V (Pi.single j 1) -
      U (Pi.single j 1) * V (Pi.single i 1)) a b) * f b))
    {x : Place} {v w : Fin 4 → ℝ} (hv : look x (now (X v)) = 0) (hw : look x (now (X w)) = 0)
    (sq : (U w * V v - U v * V w) * (U w * V v - U v * V w) = (-4 : ℂ) • 1) (hx : ∃ a, look x (f a) ≠ 0) :
    4 * look x (A * B) = look x (H * H) := by
  have lin : ∀ (W : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) a b, W v a b = ∑ i, (v i : ℂ) * W (Pi.single i 1) a b :=
    fun W v a b => by
      conv_lhs => rw [axes v]
      simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Fin.sum_univ_four]
  have lead : ∀ (W : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (C : Fun) (y y' : Fin 2 → Fun)
      (_ : ∀ i a, p k m i (y a) = C * ∑ b, num (W (Pi.single i 1) a b) * y' b) (v : Fin 4 → ℝ) (a : Fin 2),
      P k m v (y a) = C * ∑ b, num (W v a b) * y' b := fun W C y y' h v a => by
    rw [P_parts]
    refine look_ext fun x => ?_
    simp only [h, map_sum, map_mul, look_num, lin W v, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  have bil : ∀ (v w : Fin 4 → ℝ) a b, ∑ i, ∑ j, (v i : ℂ) * w j * (U (Pi.single i 1) * V (Pi.single j 1)) a b = (U v * V w) a b :=
    fun v w a b => by
      simp only [Matrix.mul_apply, lin U v, lin V w, Fin.sum_univ_four, Fin.sum_univ_two]; ring
  have dA : ∀ v, P k m v A = A' * now (X v) := fun v => by
    rw [P_parts, now_parts, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hA]; ring
  let K := U w * V v - U v * V w
  let F : Fin 2 → ℂ := fun a => look x (f a)
  have way1 : ∀ a, look x (com (P k m v) (P k m w) (f a)) = look x (A * B) * (K *ᵥ F) a := fun a => by
    rw [com_apply, lead U A f g h1, lead U A f g h1]
    simp only [Derivation.leibniz, D_num, dA, lead V B g f h2, smul_eq_mul, map_sub, map_add, map_mul, hv, hw, look_num,
      Fin.sum_univ_two, K, F, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply]
    ring
  have way2 : ∀ a, look x (com (P k m v) (P k m w) (f a)) = look x (H * H) * (1 / 4 * (K *ᵥ F) a) := fun a => by
    rw [flat v w x hv hw, map_mul]
    congr 1
    simp only [map_sum, map_mul, look_num, t, map_neg, Matrix.sub_apply]
    have e : (K *ᵥ F) a = ∑ b, ((∑ i, ∑ j, (w i : ℂ) * v j * (U (Pi.single i 1) * V (Pi.single j 1)) a b) -
        ∑ i, ∑ j, (v i : ℂ) * w j * (U (Pi.single i 1) * V (Pi.single j 1)) a b) * F b := by
      simp only [bil]; rfl
    rw [e]
    exact spread (fun i => (v i : ℂ)) (fun i => (w i : ℂ)) (fun i j b => (U (Pi.single i 1) * V (Pi.single j 1)) a b) F
  obtain ⟨a, ha⟩ := hx
  by_contra no
  have z : K *ᵥ F = 0 := funext fun a => by
    have e := (way1 a).symm.trans (way2 a)
    have : (4 * look x (A * B) - look x (H * H)) * (K *ᵥ F) a = 0 := by linear_combination 4 * e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr no)
  have z' := congrArg (K *ᵥ ·) z
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at z'
  rw [show K * K = _ from sq, Matrix.smul_mulVec, Matrix.one_mulVec] at z'
  have := congrFun z' a
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact ha ((mul_eq_zero.mp this).resolve_left (by norm_num))

/-- **The strength has to follow the expansion.** Suppose that all ten
    constraints hold in the expanding universe with strengths A and B that
    change only with its time. Wherever an amplitude is not zero, four times
    their product is the square of the rate of expansion. -/
theorem tied {A B A' B' : Fun} {φ : Pair → Fun} (hA : ∀ i, p k m i A = A' * T i) (hB : ∀ i, p k m i B = B' * T i)
    (s : ∀ i j s, One.idle l i j φ s = 0)
    (h1 : ∀ i a, p k m i (φ (.inl a)) = A * ∑ b, num (pauli (Pi.single i 1) a b) * φ (.inr b))
    (h2 : ∀ i a, p k m i (φ (.inr a)) = B * ∑ b, num (rev (Pi.single i 1) a b) * φ (.inl b))
    (x : Place) (hx : ∃ s, look x (φ s) ≠ 0) : 4 * look x (A * B) = look x (H * H) := by
  obtain ⟨v, w, hv, hw, k1, k2⟩ := space x
  have g4 : ∀ i j a b, (pauli (Pi.single i 1) * rev (Pi.single j 1) - pauli (Pi.single j 1) * rev (Pi.single i 1)) a b =
      4 * gen (spin i j) a b := fun i j a b => by
    rw [spin_wedge, ← gen_wedge, Matrix.smul_apply, Complex.real_smul]; norm_num
  obtain ⟨a | a, ha⟩ := hx
  · refine must pauli rev hA h1 h2 (fun i j a => ?_) hv hw k1 ⟨a, ha⟩
    have e := s i j (.inl a)
    rw [One.idle, (act_E _ _ _).1] at e
    refine look_ext fun y => ?_
    have e' := congrArg (look y) e
    simp only [map_add, map_mul, look_num, map_zero] at e'
    simp only [g4, map_neg, map_mul, look_num, Fin.sum_univ_two, map_add]
    linear_combination e'
  · rw [mul_comm A B]
    refine must rev pauli hB h2 h1 (fun i j a => ?_) hv hw k2 ⟨a, ha⟩
    have e := s i j (.inr a)
    rw [One.idle, (act_E _ _ _).2] at e
    have g5 : ∀ b, (rev (Pi.single i 1) * pauli (Pi.single j 1) - rev (Pi.single j 1) * pauli (Pi.single i 1)) a b =
        -(4 * star (gen (spin i j) b a)) := fun b => by
      have q := congrArg star (g4 i j b a)
      rw [← conjTranspose_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Flow.rev_star, Flow.rev_star,
        pauli_hermitian, pauli_hermitian, star_mul', star_ofNat] at q
      rw [← q, Matrix.sub_apply, Matrix.sub_apply]; ring
    refine look_ext fun y => ?_
    have e' := congrArg (look y) e
    simp only [map_add, map_mul, map_neg, look_num, map_zero] at e'
    simp only [g5, map_neg, map_mul, look_num, Fin.sum_univ_two, map_add]
    linear_combination e'

#print axioms com_parts
#print axioms flat
#print axioms space
#print axioms must
#print axioms tied
end Tied
