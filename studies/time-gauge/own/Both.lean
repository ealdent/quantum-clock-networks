import Load
import Swing

/- The energy and the momentum of the pair. They are conserved in every
   spacetime, so the pair can be the matter in Einstein's equations. -/
namespace Both
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Pull Load
open One (Pair wave D)
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B] {bar : B →+* B}
  {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B} {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B}

/-! ## Both parts -/

/-- The matrices of the interaction as functions of the reading. -/
noncomputable def R (B : Type*) [CommRing B] [Algebra ℂ B] (k : Fin 4) : Matrix (Fin 2) (Fin 2) B := (rev (Pi.single k 1)).map (algebraMap ℂ B)
noncomputable def P (B : Type*) [CommRing B] [Algebra ℂ B] (k : Fin 4) : Matrix (Fin 2) (Fin 2) B := (pauli (Pi.single k 1)).map (algebraMap ℂ B)

theorem two_st (v w : Fin 4 → ℝ) : rev v * pauli w + rev w * pauli v = ((2 * form v w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a1, a2, a3, a4⟩ := Swing.rev_entries v
  obtain ⟨b1, b2, b3, b4⟩ := Swing.rev_entries w
  rw [form_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3, a4, b1, b2, b3, b4, pauli]
  · linear_combination (2 * (v 2 : ℂ) * w 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination (2 * (v 2 : ℂ) * w 2) * Complex.I_sq
theorem two_ts (v w : Fin 4 → ℝ) : pauli v * rev w + pauli w * rev v = ((2 * form v w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := congrArg conjTranspose (two_st v w)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, Flow.rev_star, Flow.rev_star, pauli_hermitian, pauli_hermitian,
    conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal] at h
  rw [← h, add_comm]
theorem d_form (i j : Fin 4) : ((form (Pi.single i 1) (Pi.single j 1) : ℝ) : ℂ) = d signs i j := by
  rw [form_single]
  by_cases h : i = j
  · subst h; simp [d, signs, δ]
  · simp [d, signs, δ, h]

/-- The matrices as functions. -/
theorem lift {M N M' N' : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} (h : M * N + M' * N' = (2 * c) • 1) :
    M.map (algebraMap ℂ B) * N.map (algebraMap ℂ B) + M'.map (algebraMap ℂ B) * N'.map (algebraMap ℂ B) = (2 * algebraMap ℂ B c) • 1 := by
  have two : algebraMap ℂ B 2 = 2 := map_ofNat _ 2
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), h]
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, two]
  by_cases e : a = b
  · rw [e, Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, map_zero]

theorem st (i j : Fin 4) : R B i * P B j + R B j * P B i = (2 * g B i j) • 1 := lift (by rw [two_st, ← d_form]; push_cast; rfl)
theorem ts (i j : Fin 4) : P B i * R B j + P B j * R B i = (2 * g B i j) • 1 := lift (by rw [two_ts, ← d_form]; push_cast; rfl)
theorem R_her (S : Conjugate bar p l) (k : Fin 4) (x y : Fin 2) : bar (R B k x y) = R B k y x := by
  show bar (algebraMap ℂ B _) = algebraMap ℂ B _
  rw [S.num]; congr 1; exact congrFun (congrFun (Flow.rev_star _) y) x
theorem P_her (S : Conjugate bar p l) (k : Fin 4) (x y : Fin 2) : bar (P B k x y) = P B k y x := by
  show bar (algebraMap ℂ B _) = algebraMap ℂ B _
  rw [S.num]; congr 1; exact congrFun (congrFun (pauli_hermitian _) y) x
theorem R_fix (D : Derivation ℂ B B) (k : Fin 4) (x y : Fin 2) : D (R B k x y) = 0 := D.map_algebraMap _
theorem P_fix (D : Derivation ℂ B B) (k : Fin 4) (x y : Fin 2) : D (P B k x y) = 0 := D.map_algebraMap _

theorem four_gen (i j : Fin 4) (a b : Fin 2) :
    (pauli (Pi.single i 1) * rev (Pi.single j 1) - pauli (Pi.single j 1) * rev (Pi.single i 1)) a b = 4 * gen (spin i j) a b := by
  rw [Cosmos.spin_wedge, ← gen_wedge, Matrix.smul_apply, Complex.real_smul]; norm_num
theorem four_gen' (i j : Fin 4) (a b : Fin 2) :
    (rev (Pi.single i 1) * pauli (Pi.single j 1) - rev (Pi.single j 1) * pauli (Pi.single i 1)) a b = -(4 * star (gen (spin i j) b a)) := by
  have q := congrArg star (four_gen i j b a)
  rw [← conjTranspose_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Flow.rev_star, Flow.rev_star,
    pauli_hermitian, pauli_hermitian, star_mul', star_ofNat] at q
  rw [← q, Matrix.sub_apply, Matrix.sub_apply]; ring

variable {ψ : Pair → B}
/-- The two parts of the state. -/
def one (ψ : Pair → B) (a : Fin 2) : B := ψ (.inl a)
def two (ψ : Pair → B) (a : Fin 2) : B := ψ (.inr a)

theorem lift_sub (M N M' N' : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → B) (x : Fin 2) :
    ((M.map (algebraMap ℂ B) * N.map (algebraMap ℂ B) - M'.map (algebraMap ℂ B) * N'.map (algebraMap ℂ B)) *ᵥ φ) x =
      ∑ y, algebraMap ℂ B ((M * N - M' * N') x y) * φ y := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _)]; rfl

/-- The idle constraints say how both parts turn with the readings. -/
theorem half_one (idle : ∀ i j s, One.idle l i j ψ s = 0) : Half l (R B) (P B) (one ψ) where
  st := st
  ts := ts
  spins i j x := by
    have e := idle i j (.inl x)
    have a : act (One.E (spin i j)) ψ (.inl x) = ∑ y, algebraMap ℂ B (gen (spin i j) x y) * one ψ y := by
      simp [act, One.E, Fintype.sum_sum_type, one]
    rw [One.idle, a] at e
    unfold R P
    rw [lift_sub]
    simp only [four_gen, map_mul, Fin.sum_univ_two] at e ⊢
    have q : algebraMap ℂ B 4⁻¹ * algebraMap ℂ B 4 = 1 := by rw [← map_mul]; norm_num
    show l i j (ψ (.inl x)) = _
    linear_combination e + (algebraMap ℂ B (gen (spin i j) x 0) * one ψ 0 + algebraMap ℂ B (gen (spin i j) x 1) * one ψ 1) * q
theorem half_two (idle : ∀ i j s, One.idle l i j ψ s = 0) : Half l (P B) (R B) (two ψ) where
  st := ts
  ts := st
  spins i j x := by
    have e := idle i j (.inr x)
    have a : act (One.E (spin i j)) ψ (.inr x) = -∑ y, algebraMap ℂ B (star (gen (spin i j) y x)) * two ψ y := by
      simp [act, One.E, Fintype.sum_sum_type, two]
    rw [One.idle, a] at e
    unfold R P
    rw [lift_sub]
    simp only [four_gen', map_mul, map_neg, Fin.sum_univ_two] at e ⊢
    have q : algebraMap ℂ B 4⁻¹ * algebraMap ℂ B 4 = 1 := by rw [← map_mul]; norm_num
    show l i j (ψ (.inr x)) = _
    linear_combination e - (algebraMap ℂ B (star (gen (spin i j) 0 x)) * two ψ 0 + algebraMap ℂ B (star (gen (spin i j) 1 x)) * two ψ 1) * q

theorem wave_one {μ ν : ℂ} (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) (x : Fin 2) :
    ∑ b, sg B signs b * (R B b *ᵥ fun y => p b (one ψ y)) x = algebraMap ℂ B μ * two ψ x := (Flow.wave_split W x).1
theorem wave_two {μ ν : ℂ} (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) (x : Fin 2) :
    ∑ b, sg B signs b * (P B b *ᵥ fun y => p b (two ψ y)) x = algebraMap ℂ B ν * one ψ x := (Flow.wave_split W x).2

/-- What a part carries, minus its conjugate: twice the imaginary part. -/
def twice (bar : B →+* B) (p : Fin 4 → Derivation ℂ B B) (s : Fin 4 → Matrix (Fin 2) (Fin 2) B) (φ : Fin 2 → B) (b a : Fin 4) : B :=
  carry bar p s φ b a - bar (carry bar p s φ b a)

/-- **The energy and the momentum of the pair.** The entry for the time and
    the time is the density of energy. The numbers α and β are the weights of
    the two parts. -/
noncomputable def load (bar : B →+* B) (p : Fin 4 → Derivation ℂ B B) (α β : ℝ) (ψ : Pair → B) (a b : Fin 4) : B :=
  algebraMap ℂ B (Complex.I / 4) * (algebraMap ℂ B α * (twice bar p (R B) (one ψ) b a + twice bar p (R B) (one ψ) a b) +
    algebraMap ℂ B β * (twice bar p (P B) (two ψ) b a + twice bar p (P B) (two ψ) a b))

theorem load_symm (α β : ℝ) (a b : Fin 4) : load bar p α β ψ a b = load bar p α β ψ b a := by unfold load; ring

theorem kept (S : Conjugate bar p l) (C : Curved signs p l r) {μ ν : ℂ} (idle : ∀ i j s, One.idle l i j ψ s = 0)
    (w1 : ∀ x, ∑ b, sg B signs b * (R B b *ᵥ fun y => p b (one ψ y)) x = algebraMap ℂ B μ * two ψ x)
    (w2 : ∀ x, ∑ b, sg B signs b * (P B b *ᵥ fun y => p b (two ψ y)) x = algebraMap ℂ B ν * one ψ x) {α β : ℝ} (fit : α * μ + β * star ν = 0) (a : Fin 4) :
    ∑ b, sg B signs b * p b (load bar p α β ψ a b) = 0 := by
  have fx : ∀ (c : ℂ) a, p a (algebraMap ℂ B c) = 0 := fun c a => (p a).map_algebraMap c
  have o := half_one (l := l) idle
  have t := half_two (l := l) idle
  have o1 := leaves S C o (R_her S) (fun a => R_fix (p a)) (fx μ) w1 a
  have t1 := leaves S C t (P_her S) (fun a => P_fix (p a)) (fx ν) w2 a
  have o2 := leaves_too S C o (R_her S) (fun a => R_fix (p a)) (fx μ) w1 w2 a
  have t2 := leaves_too S C t (P_her S) (fun a => P_fix (p a)) (fx ν) w2 w1 a
  have e : ∑ b, sg B signs b * p b (load bar p α β ψ a b) = algebraMap ℂ B (Complex.I / 4) *
      (algebraMap ℂ B α * (∑ b, sg B signs b * p b (twice bar p (R B) (one ψ) b a) + ∑ b, sg B signs b * p b (twice bar p (R B) (one ψ) a b)) +
        algebraMap ℂ B β * (∑ b, sg B signs b * p b (twice bar p (P B) (two ψ) b a) + ∑ b, sg B signs b * p b (twice bar p (P B) (two ψ) a b))) := by
    simp only [load, Derivation.leibniz, map_add, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero, Fin.sum_univ_four]; ring
  rw [e]
  unfold twice
  rw [o1, t1, o2, t2]
  have f1 : algebraMap ℂ B α * algebraMap ℂ B μ + algebraMap ℂ B β * algebraMap ℂ B (star ν) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, fit, map_zero]
  have f2 : algebraMap ℂ B α * algebraMap ℂ B (star μ) + algebraMap ℂ B β * algebraMap ℂ B ν = 0 := by
    have := congrArg star fit
    rw [star_add, star_mul', star_mul', star_star, star_zero] at this
    rw [← map_mul, ← map_mul, ← map_add, ← map_zero (algebraMap ℂ B), ← this]
    simp
  simp only [map_add, map_mul, S.num, star_star]
  let U : B := dot bar (one ψ) fun x => p a (two ψ x)
  let V : B := dot bar (two ψ) fun x => p a (one ψ x)
  linear_combination algebraMap ℂ B (Complex.I / 4) * (f1 * (U - bar V) + f2 * (V - bar U) +
    (algebraMap ℂ B ν * f1 - algebraMap ℂ B (star ν) * f2) * dot bar (one ψ) (R B a *ᵥ one ψ) +
    (algebraMap ℂ B μ * f2 - algebraMap ℂ B (star μ) * f1) * dot bar (two ψ) (P B a *ᵥ two ψ))

/-- **The energy and the momentum of the pair are conserved in every
    spacetime.** Here p, l and r are the shifts, the idle moves and the
    curvature of any four-dimensional spacetime. -/
theorem conserved (S : Conjugate bar p l) (C : Curved signs p l r) {μ ν : ℂ} (idle : ∀ i j s, One.idle l i j ψ s = 0)
    (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) {α β : ℝ} (fit : α * μ + β * star ν = 0) (a : Fin 4) :
    ∑ b, sg B signs b * p b (load bar p α β ψ a b) = 0 := kept S C idle (wave_one W) (wave_two W) fit a

/-! ## What bends spacetime and what changes -/

omit [Algebra ℂ B] in
theorem overlap_eq : dot bar (one ψ) (two ψ) = Flow.overlap bar ψ := rfl

/-- The trace of the energy and the momentum. -/
theorem trace (S : Conjugate bar p l) {μ ν : ℂ} (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) {α β : ℝ} (fit : α * μ + β * star ν = 0) :
    ∑ a, sg B signs a * load bar p α β ψ a a = algebraMap ℂ B (Complex.I * α) *
      (algebraMap ℂ B μ * Flow.overlap bar ψ - bar (algebraMap ℂ B μ * Flow.overlap bar ψ)) := by
  have k1 : ∑ a, sg B signs a * carry bar p (R B) (one ψ) a a = algebraMap ℂ B μ * Flow.overlap bar ψ := by
    unfold carry
    rw [← dot_sum]; simp only [wave_one W]
    rw [← overlap_eq]; simp only [dot, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have k2 : ∑ a, sg B signs a * carry bar p (P B) (two ψ) a a = algebraMap ℂ B ν * bar (Flow.overlap bar ψ) := by
    unfold carry
    rw [← dot_sum]; simp only [wave_two W]
    rw [← overlap_eq, dot_back S]; simp only [dot, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have b1 : ∑ a, sg B signs a * bar (carry bar p (R B) (one ψ) a a) = bar (algebraMap ℂ B μ * Flow.overlap bar ψ) := by
    rw [← k1]; simp only [map_sum, map_mul, real_sign S]
  have b2 : ∑ a, sg B signs a * bar (carry bar p (P B) (two ψ) a a) = bar (algebraMap ℂ B ν * bar (Flow.overlap bar ψ)) := by
    rw [← k2]; simp only [map_sum, map_mul, real_sign S]
  have e : ∑ a, sg B signs a * load bar p α β ψ a a = algebraMap ℂ B (Complex.I / 4) * (2 *
      (algebraMap ℂ B α * (∑ a, sg B signs a * carry bar p (R B) (one ψ) a a - ∑ a, sg B signs a * bar (carry bar p (R B) (one ψ) a a)) +
        algebraMap ℂ B β * (∑ a, sg B signs a * carry bar p (P B) (two ψ) a a - ∑ a, sg B signs a * bar (carry bar p (P B) (two ψ) a a)))) := by
    simp only [load, twice, Fin.sum_univ_four]; ring
  rw [e, k1, k2, b1, b2]
  have f1 : algebraMap ℂ B α * algebraMap ℂ B μ + algebraMap ℂ B β * algebraMap ℂ B (star ν) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, fit, map_zero]
  have f2 : algebraMap ℂ B α * algebraMap ℂ B (star μ) + algebraMap ℂ B β * algebraMap ℂ B ν = 0 := by
    have := congrArg star fit
    rw [star_add, star_mul', star_mul', star_star, star_zero] at this
    rw [← map_mul, ← map_mul, ← map_add, ← map_zero (algebraMap ℂ B), ← this]
    simp
  have i4 : algebraMap ℂ B (Complex.I / 4) * 4 = algebraMap ℂ B Complex.I := by
    rw [← map_ofNat (algebraMap ℂ B) 4, ← map_mul]; congr 1; ring
  simp only [map_mul, S.num, S.back]
  linear_combination (algebraMap ℂ B α * (algebraMap ℂ B μ * Flow.overlap bar ψ - algebraMap ℂ B (star μ) * bar (Flow.overlap bar ψ))) * i4 +
    2 * algebraMap ℂ B (Complex.I / 4) * (f2 * bar (Flow.overlap bar ψ) - f1 * Flow.overlap bar ψ)

/-- **What bends spacetime and what changes compete.** At every reading, the
    square of the trace of energy and momentum and the square of the weight
    that passes between the parts add up to a multiple of the squared length
    of the flow. -/
theorem compete (S : Conjugate bar p l) {μ ν : ℂ} (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) {α β : ℝ} (fit : α * μ + β * star ν = 0)
    {q : B →ₐ[ℂ] ℂ} (hq : Actual bar q) :
    q (∑ a, sg B signs a * load bar p α β ψ a a) ^ 2 + (α * q (Flow.out p (Flow.first bar ψ))) ^ 2 =
      ((4 * α ^ 2 * Complex.normSq μ * form (Flow.whole q ψ) (Flow.whole q ψ) : ℝ) : ℂ) := by
  rw [trace S W fit, (Flow.exchanged S W).1, Flow.whole, Flow.together, ← Flow.overlap_value hq]
  simp only [map_mul, map_sub, map_add, hq _, AlgHom.commutes]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, RCLike.star_def]
  linear_combination (α ^ 2 * (μ * q (Flow.overlap bar ψ) - (starRingEnd ℂ) μ * (starRingEnd ℂ) (q (Flow.overlap bar ψ))) ^ 2) * Complex.I_sq

/-! ## Ten constraints -/

theorem four_sum {U V : Fin 4 → Matrix (Fin 2) (Fin 2) B} (h : ∀ i j, U i * V j + U j * V i = (2 * g B i j) • 1) {c : B} {φ χ : Fin 2 → B}
    (e : ∀ k x, p k (φ x) = c * (V k *ᵥ χ) x) (x : Fin 2) :
    ∑ b, sg B signs b * (U b *ᵥ fun y => p b (φ y)) x = 4 * c * χ x := by
  have k : ∀ b, sg B signs b * (U b *ᵥ fun y => p b (φ y)) x = c * χ x := fun b => by
    have m : (U b *ᵥ fun y => p b (φ y)) x = c * ((U b * V b) *ᵥ χ) x := by
      rw [← Matrix.mulVec_mulVec]
      simp only [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have half : algebraMap ℂ B 2⁻¹ * 2 = 1 := by rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul]; norm_num
    have n : ((U b * V b) *ᵥ χ) x = sg B signs b * χ x := by
      have w := congrArg (fun M => (M *ᵥ χ) x) (h b b)
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g_eq, if_true] at w
      linear_combination algebraMap ℂ B 2⁻¹ * w + (sg B signs b * χ x - ((U b * V b) *ᵥ χ) x) * half
    rw [m, n]; linear_combination c * χ x * unit (B := B) b
  simp only [k, sum_const, card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul]; push_cast; ring

theorem pairing {U V : Fin 4 → Matrix (Fin 2) (Fin 2) B} (h : ∀ i j, U i * V j + U j * V i = (2 * g B i j) • 1) {c : B} {φ χ : Fin 2 → B}
    (e : ∀ k x, p k (φ x) = c * (V k *ᵥ χ) x) (i j : Fin 4) :
    carry bar p U φ i j + carry bar p U φ j i = 2 * g B i j * (c * dot bar φ χ) := by
  have m : ∀ i j, carry bar p U φ i j = c * dot bar φ ((U i * V j) *ᵥ χ) := fun i j => by
    rw [← Matrix.mulVec_mulVec]
    simp only [carry, dot, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have w := congrArg (fun M => dot bar φ (M *ᵥ χ)) (h i j)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at w
  have w1 : dot bar φ ((U i * V j) *ᵥ χ + (U j * V i) *ᵥ χ) = dot bar φ ((U i * V j) *ᵥ χ) + dot bar φ ((U j * V i) *ᵥ χ) := by
    simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
  have w2 : dot bar φ ((2 * g B i j) • χ) = 2 * g B i j * dot bar φ χ := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [w1, w2] at w
  rw [m, m]; linear_combination c * w

/-- **A pair that obeys all ten constraints is not matter.** Its energy and
    momentum are a fixed number times the interval, like a cosmological
    constant. -/
theorem empty (S : Conjugate bar p l) (C : Curved signs p l r) {a b : ℂ} (idle : ∀ i j s, One.idle l i j ψ s = 0)
    (h1 : ∀ k x, p k (one ψ x) = algebraMap ℂ B a * (P B k *ᵥ two ψ) x)
    (h2 : ∀ k x, p k (two ψ x) = algebraMap ℂ B b * (R B k *ᵥ one ψ) x)
    {α β : ℝ} (fit : α * a + β * star b = 0) :
    ∃ N : B, (∀ k, p k N = 0) ∧ ∀ i j, load bar p α β ψ i j = N * g B i j := by
  let X : B := algebraMap ℂ B a * dot bar (one ψ) (two ψ)
  let Y : B := algebraMap ℂ B b * dot bar (two ψ) (one ψ)
  let N : B := algebraMap ℂ B (Complex.I / 4) * (2 * (algebraMap ℂ B α * (X - bar X) + algebraMap ℂ B β * (Y - bar Y)))
  have rg : ∀ i j, bar (g B i j) = g B i j := fun i j => by
    rw [g_eq]; split_ifs
    · exact real_sign S j
    · exact map_zero _
  have eq : ∀ i j, load bar p α β ψ i j = N * g B i j := fun i j => by
    have m1 : carry bar p (R B) (one ψ) i j + carry bar p (R B) (one ψ) j i = 2 * g B i j * X := pairing st h1 i j
    have m2 : carry bar p (P B) (two ψ) i j + carry bar p (P B) (two ψ) j i = 2 * g B i j * Y := pairing ts h2 i j
    have n1 := congrArg bar m1
    have n2 := congrArg bar m2
    simp only [map_add, map_mul, map_ofNat, rg] at n1 n2
    unfold load twice
    show _ = algebraMap ℂ B (Complex.I / 4) * (2 * (algebraMap ℂ B α * (X - bar X) + algebraMap ℂ B β * (Y - bar Y))) * g B i j
    linear_combination algebraMap ℂ B (Complex.I / 4) * (algebraMap ℂ B α * (m1 - n1) + algebraMap ℂ B β * (m2 - n2))
  refine ⟨N, fun k => ?_, eq⟩
  have four : ∀ c : ℂ, 4 * algebraMap ℂ B c = algebraMap ℂ B (4 * c) := fun c => by rw [map_mul, map_ofNat]
  have c := kept S C (μ := 4 * a) (ν := 4 * b) idle (fun x => by rw [← four]; exact four_sum st h1 x)
    (fun x => by rw [← four]; exact four_sum ts h2 x) (α := α) (β := β) (by rw [star_mul', star_ofNat]; linear_combination 4 * fit) k
  have e : ∀ j, sg B signs j * p j (load bar p α β ψ k j) = sg B signs j * p j N * g B j k := fun j => by
    rw [eq, Derivation.leibniz, show p j (g B k j) = 0 from (p j).map_algebraMap _, smul_zero, zero_add, smul_eq_mul, g_symm k j]; ring
  simp only [e] at c
  rwa [pick] at c

/-! ## Einstein's equations -/

/-- **The pair as the matter in Einstein's equations.** If the clocks see light
    focused in proportion to the energy that the pair puts in its way, then
    Einstein's equations hold with the pair as the source, up to one constant. -/
theorem source (S : Conjugate bar p l) (C : Curved signs p l r) {μ ν : ℂ} (idle : ∀ i j s, One.idle l i j ψ s = 0)
    (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) {α β : ℝ} (fit : α * μ + β * star ν = 0) (κ : ℂ)
    (light : ∀ v : Fin 4 → ℝ, form v v = 0 → Source.beam (ricci signs r) v = Source.beam (fun a b => algebraMap ℂ B κ * load bar p α β ψ a b) v) :
    ∃ c : B, (∀ i, p i c = 0) ∧ ∀ a b, einstein signs r a b + c * algebraMap ℂ B (d signs a b) = algebraMap ℂ B κ * load bar p α β ψ a b :=
  Source.matter C (fun a c => by rw [load_symm]) (fun a => by
    have := conserved S C idle W fit a
    calc _ = algebraMap ℂ B κ * ∑ b, sg B signs b * p b (load bar p α β ψ a b) := by
          rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
          rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]; ring
      _ = 0 := by rw [this, mul_zero]) light

omit [Algebra ℂ B] in
theorem count {f : Fin 4 → B} (h : ∀ a, f a = 1) : ∑ a, f a = 4 := by simp [h]

theorem d_trace : ∑ a, sg B signs a * algebraMap ℂ B (d signs a a) = 4 :=
  count fun a => by rw [show algebraMap ℂ B (d signs a a) = sg B signs a from by have := g_eq (B := B) a a; rwa [if_pos rfl] at this]; exact unit a

theorem einstein_trace : ∑ a, sg B signs a * einstein signs r a a = -total signs r := by
  have e : ∑ a, sg B signs a * einstein signs r a a = total signs r -
      algebraMap ℂ B 2⁻¹ * total signs r * ∑ a, sg B signs a * algebraMap ℂ B (d signs a a) := by
    rw [mul_sum, total, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold einstein total; ring
  have half : algebraMap ℂ B 2⁻¹ * 2 = 1 := by rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul]; norm_num
  rw [e, d_trace]; linear_combination -2 * total signs r * half

/-- **Curvature against change.** Where Einstein's equations hold with the pair
    as the source, the total curvature beyond that of empty space and the
    weight that passes between the parts share one budget. -/
theorem budget (S : Conjugate bar p l) {μ ν : ℂ} (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) {α β : ℝ} (fit : α * μ + β * star ν = 0)
    {κ : ℂ} {c : B} (E : ∀ a b, einstein signs r a b + c * algebraMap ℂ B (d signs a b) = algebraMap ℂ B κ * load bar p α β ψ a b)
    {q : B →ₐ[ℂ] ℂ} (hq : Actual bar q) :
    (q (total signs r) - 4 * q c) ^ 2 + (κ * α * q (Flow.out p (Flow.first bar ψ))) ^ 2 =
      κ ^ 2 * ((4 * α ^ 2 * Complex.normSq μ * form (Flow.whole q ψ) (Flow.whole q ψ) : ℝ) : ℂ) := by
  have h : algebraMap ℂ B κ * ∑ a, sg B signs a * load bar p α β ψ a a = -total signs r + 4 * c := by
    rw [← einstein_trace, ← d_trace (B := B), mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by linear_combination -sg B signs a * E a a
  have h' := congrArg q h
  simp only [map_mul, map_add, map_neg, AlgHom.commutes, map_ofNat, Algebra.algebraMap_self, RingHom.id_apply] at h'
  rw [← compete S W fit hq]
  linear_combination (q (total signs r) - 4 * q c - κ * q (∑ a, sg B signs a * load bar p α β ψ a a)) * h'

#print axioms conserved
#print axioms trace
#print axioms compete
#print axioms empty
#print axioms source
#print axioms budget
end Both
