import Exchange
import Curve

/- A state that obeys all timeless constraints although the symmetry is
   broken. The universe is made of clocks and the pair of `Exchange`, two
   parts with two levels each that exchange an excitation. -/
namespace Timeless
open Finset Matrix Table Bend Curve Light Model Exchange Four

/-- The signs of the interval as complex numbers. -/
def signs (i : Fin 4) : ℂ := (Light.sign 3 i : ℂ)

/-- A shift along an axis. -/
noncomputable def step (i : Fin 4) : Moves 3 := (Pi.single i 1, 0)
/-- A rotation or a change of velocity. -/
noncomputable def spin (i j : Fin 4) : Skew 3 := ⟨rot i j, rot_skew i j⟩

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- A matrix acts on the state of the pair, which depends on the readings. -/
def act (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (ψ : Fin 2 ⊕ Fin 2 → B) (s : Fin 2 ⊕ Fin 2) : B :=
  ∑ u, algebraMap ℂ B (M s u) * ψ u

/-- The timeless constraints. Each constraint has a term for the clocks and a
    term for the pair, and the sum of the two gives zero. The terms of the
    pair are those of the symmetric pattern with curvature Λ. -/
structure Obeys (Λ : ℝ) (p : Fin 4 → Derivation ℂ B B) (l : Fin 4 → Fin 4 → Derivation ℂ B B)
    (ψ : Fin 2 ⊕ Fin 2 → B) : Prop where
  steps : ∀ i s, p i (ψ s) + act (exchange Λ (step i)) ψ s = 0
  spins : ∀ i j s, l i j (ψ s) + act (exchange Λ (0, spin i j)) ψ s = 0

theorem act_twice {D E : Derivation ℂ B B} {X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} {ψ : Fin 2 ⊕ Fin 2 → B}
    (hD : ∀ s, D (ψ s) + act X ψ s = 0) (hE : ∀ s, E (ψ s) + act Y ψ s = 0) (s : Fin 2 ⊕ Fin 2) :
    D (E (ψ s)) = act (Y * X) ψ s := by
  rw [eq_neg_of_add_eq_zero_left (hE s)]
  unfold act
  rw [map_neg, map_sum]
  have : ∀ u, D (algebraMap ℂ B (Y s u) * ψ u) = - ∑ v, algebraMap ℂ B (Y s u * X u v) * ψ v := fun u => by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
      eq_neg_of_add_eq_zero_left (hD u), act, mul_neg, mul_sum]
    congr 1
    exact sum_congr rfl fun v _ => by rw [map_mul]; ring
  simp only [this, sum_neg_distrib, neg_neg]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply, map_sum, sum_mul]

theorem step_step (Λ : ℝ) (i j : Fin 4) : table Λ (step i) (step j) = (0, Λ • spin i j) := by
  refine Prod.ext (by rw [table_fst]; simp [step]) (Subtype.ext <| LinearMap.ext fun v => ?_)
  rw [table_snd]
  show _ = Λ • rot i j v
  simp only [step, ZeroMemClass.coe_zero, LinearMap.zero_apply, sub_zero, zero_add, form_single, rot_apply]
  congr 1
  funext r
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, turn, δ, Pi.single_apply]
  ring

/-- How the commutators at a reading q differ from the symmetric pattern with
    curvature Λ: the idle constraint that is left over. -/
noncomputable def rest (Λ : ℝ) (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B) (q : B →ₐ[ℂ] ℂ) (i j : Fin 4) : Skew 3 :=
  ∑ k, ∑ m, ((2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re) • spin k m - Λ • spin i j

variable {Λ : ℝ} {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B}
  {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B} {ψ : Fin 2 ⊕ Fin 2 → B}

/-- **What is left over does nothing to the pair.** -/
theorem hold (C : Curved signs p l r) (O : Obeys Λ p l ψ) (q : B →ₐ[ℂ] ℂ) (real : ∀ i j k m, (q (r i j k m)).im = 0)
    (i j : Fin 4) : exchange Λ (0, rest Λ r q i j) *ᵥ (fun s => q (ψ s)) = 0 := by
  have qact : ∀ M s, q (act M ψ s) = (M *ᵥ fun s => q (ψ s)) s := fun M s => by
    unfold act
    rw [map_sum]
    show _ = ∑ u, M s u * q (ψ u)
    exact sum_congr rfl fun u _ => by rw [map_mul, AlgHom.commutes]; rfl
  -- the commutator of two shifts, computed in two ways
  have one : ∀ s, q (com (p i) (p j) (ψ s)) = - ((exchange Λ (0, Λ • spin i j)) *ᵥ fun s => q (ψ s)) s := fun s => by
    rw [com_apply, act_twice (O.steps i) (O.steps j), act_twice (O.steps j) (O.steps i), map_sub, qact, qact,
      ← step_step, exchange_comm, sub_mulVec, Pi.sub_apply]
    ring
  have two : ∀ s, q (com (p i) (p j) (ψ s)) = - ∑ k, ∑ m,
      ((2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re : ℝ) *
        ((exchange Λ (0, spin k m)) *ᵥ fun s => q (ψ s)) s := fun s => by
    rw [C.bend, mix_apply, map_mul, AlgHom.commutes, map_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [eq_neg_of_add_eq_zero_left (O.spins k m s), map_mul, map_neg, qact, map_mul, map_mul]
    have e : q (r i j k m) = ((q (r i j k m)).re : ℂ) := Complex.ext rfl (by rw [real]; simp)
    have g : ∀ k, q (sg B signs k) = (Light.sign 3 k : ℂ) := fun k => AlgHom.commutes _ _
    rw [g, g, e]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_re, map_inv₀, map_ofNat]
    ring
  let E : Skew 3 →ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℂ) :=
    { toFun := fun h => exchange Λ (0, h) *ᵥ fun s => q (ψ s)
      map_add' := fun x y => by
        rw [← add_mulVec, ← map_add]; simp
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← smul_mulVec, ← map_smul]; simp }
  show E (rest Λ r q i j) = 0
  have less : ∀ (x y : Skew 3) (c : ℝ), E (x - c • y) = E x - c • E y := fun x y c => by
    have e : x - c • y + c • y = x := sub_add_cancel x (c • y)
    have := E.map_add (x - c • y) (c • y)
    rw [e, E.map_smul] at this
    exact eq_sub_of_add_eq this.symm
  unfold rest
  rw [less]
  simp only [map_sum, map_smul]
  funext s
  have h := (one s).symm.trans (two s)
  rw [neg_inj] at h
  have h1 : (E (spin i j)) s = ((exchange Λ (0, spin i j)) *ᵥ fun s => q (ψ s)) s := rfl
  have h2 : ((exchange Λ (0, Λ • spin i j)) *ᵥ fun s => q (ψ s)) s = Λ • (E (spin i j)) s :=
    congrFun (E.map_smul Λ (spin i j)) s
  rw [h2] at h
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply]
  rw [h, sub_eq_zero]
  exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => Complex.real_smul


/-! ## Idle constraints that do nothing to a two-level system -/

/-- The light ray that belongs to a state of the first part. Its matrix is
    that of the state. -/
noncomputable def ray (w : Fin 2 → ℂ) : Fin 4 → ℝ :=
  ![((w 0).re ^ 2 + (w 0).im ^ 2 + (w 1).re ^ 2 + (w 1).im ^ 2) / 2, (w 0).re * (w 1).re + (w 0).im * (w 1).im,
    (w 0).re * (w 1).im - (w 0).im * (w 1).re, ((w 0).re ^ 2 + (w 0).im ^ 2 - (w 1).re ^ 2 - (w 1).im ^ 2) / 2]

/-- The light ray that belongs to a state of the second part. It has the
    opposite direction in space. -/
noncomputable def yar (w : Fin 2 → ℂ) : Fin 4 → ℝ := ![ray w 0, - ray w 1, - ray w 2, - ray w 3]

theorem form_four (x y : Fin 4 → ℝ) : form x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := by
  have s0 : Light.sign 3 0 = 1 := rfl
  have s1 : Light.sign 3 1 = -1 := rfl
  have s2 : Light.sign 3 2 = -1 := rfl
  have s3 : Light.sign 3 3 = -1 := rfl
  rw [form_apply, Fin.sum_univ_four, s0, s1, s2, s3]; ring

theorem ray_null (w : Fin 2 → ℂ) : form (ray w) (ray w) = 0 := by
  rw [form_four]; simp only [ray, Matrix.cons_val]; ring
theorem yar_null (w : Fin 2 → ℂ) : form (yar w) (yar w) = 0 := by
  rw [form_four]; simp only [yar, ray, Matrix.cons_val]; ring

theorem ray_later {w : Fin 2 → ℂ} (h : w ≠ 0) : 0 < ray w 0 := by
  have n : 0 ≤ ray w 0 := by simp only [ray, Matrix.cons_val]; positivity
  refine lt_of_le_of_ne n fun e => h ?_
  simp only [ray, Matrix.cons_val] at e
  funext i
  have a := sq_nonneg (w 0).re; have b := sq_nonneg (w 0).im; have c := sq_nonneg (w 1).re; have d := sq_nonneg (w 1).im
  fin_cases i <;> refine Complex.ext (pow_eq_zero_iff two_ne_zero |>.mp ?_) (pow_eq_zero_iff two_ne_zero |>.mp ?_) <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

theorem yar_later {w : Fin 2 → ℂ} (h : w ≠ 0) : 0 < yar w 0 := by
  have := ray_later h
  rw [yar, Matrix.cons_val_zero]; exact this

/-- The product of the two rays is the overlap of the two states. -/
theorem overlap (w z : Fin 2 → ℂ) : 2 * form (ray w) (yar z) = Complex.normSq (star z ⬝ᵥ w) := by
  rw [form_four, Complex.normSq_apply]
  simp only [yar, ray, Matrix.cons_val, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A motion that turns the ray k only together with one other direction. The
    electric and the magnetic field of a light wave have this pattern. -/
def Along (k : Fin 4 → ℝ) (A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) : Prop :=
  form k (A (Pi.single 0 1)) = 0 ∧
    ∀ v, k 0 • A v = form k v • A (Pi.single 0 1) - form (A (Pi.single 0 1)) v • k

theorem along_of {k : Fin 4 → ℝ} {A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} {a b c p q r : ℝ} (h : Six A a b c p q r)
    (h0 : a * k 1 + b * k 2 + c * k 3 = 0) (h1 : k 0 * r = a * k 2 - b * k 1) (h2 : k 0 * q = c * k 1 - a * k 3)
    (h3 : k 0 * p = b * k 3 - c * k 2) : Along k A := by
  have e : A (Pi.single 0 1) = ![0, a, b, c] := by
    rw [h]; funext i; fin_cases i <;> simp
  refine ⟨?_, fun v => ?_⟩
  · rw [e, form_four]; simp only [Matrix.cons_val]; linear_combination -h0
  · rw [e, h v, form_four, form_four]
    funext i
    fin_cases i <;> simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · ring
    · linear_combination (-v 2) * h1 + v 3 * h2
    · linear_combination v 1 * h1 - v 3 * h3
    · linear_combination (-v 1) * h2 + v 2 * h3

section numbers
variable {a b c p q r : ℝ} {w : Fin 2 → ℂ}

theorem four_real (h : gam a b c p q r *ᵥ w = 0) :
    (c * (w 0).re + r * (w 0).im + (a - q) * (w 1).re + (p + b) * (w 1).im = 0) ∧
    (c * (w 0).im - r * (w 0).re + (a - q) * (w 1).im - (p + b) * (w 1).re = 0) ∧
    ((a + q) * (w 0).re - (b - p) * (w 0).im - c * (w 1).re - r * (w 1).im = 0) ∧
    ((a + q) * (w 0).im + (b - p) * (w 0).re - c * (w 1).im + r * (w 1).re = 0) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, gam, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, Pi.zero_apply] at h0 h1
  have a0 := congrArg Complex.re h0; have a1 := congrArg Complex.im h0
  have a2 := congrArg Complex.re h1; have a3 := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_re, Complex.zero_im] at a0 a1 a2 a3
  exact ⟨by linear_combination 2 * a0, by linear_combination 2 * a1, by linear_combination 2 * a2,
    by linear_combination 2 * a3⟩

theorem four_star (h : (gam a b c p q r)ᴴ *ᵥ w = 0) :
    (c * (w 0).re - r * (w 0).im + (a + q) * (w 1).re - (p - b) * (w 1).im = 0) ∧
    (c * (w 0).im + r * (w 0).re + (a + q) * (w 1).im + (p - b) * (w 1).re = 0) ∧
    ((a - q) * (w 0).re - (p + b) * (w 0).im - c * (w 1).re + r * (w 1).im = 0) ∧
    ((a - q) * (w 0).im + (p + b) * (w 0).re - c * (w 1).im - r * (w 1).re = 0) := by
  rw [gam_star] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, Pi.zero_apply] at h0 h1
  have a0 := congrArg Complex.re h0; have a1 := congrArg Complex.im h0
  have a2 := congrArg Complex.re h1; have a3 := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_re, Complex.zero_im] at a0 a1 a2 a3
  exact ⟨by linear_combination 2 * a0, by linear_combination 2 * a1, by linear_combination 2 * a2,
    by linear_combination 2 * a3⟩

end numbers

/-- **What does nothing to a state of the first part is of the kind of a light
    wave.** -/
theorem first_part {h : Skew 3} {w : Fin 2 → ℂ} (z : gen h *ᵥ w = 0) : Along (ray w) h.1 := by
  have s := six h
  rw [gen_of s] at z
  obtain ⟨e0, e1, e2, e3⟩ := four_real z
  refine along_of s ?_ ?_ ?_ ?_ <;> simp only [ray, Matrix.cons_val]
  · linear_combination ((w 0).re * e0 + (w 0).im * e1 + (w 1).re * e2 + (w 1).im * e3) / 2
  · linear_combination ((w 0).im * e0 - (w 0).re * e1 - (w 1).im * e2 + (w 1).re * e3) / 2
  · linear_combination (- (w 1).re * e0 - (w 1).im * e1 + (w 0).re * e2 + (w 0).im * e3) / 2
  · linear_combination ((w 1).im * e0 - (w 1).re * e1 + (w 0).im * e2 - (w 0).re * e3) / 2

/-- The same for the second part. -/
theorem second_part {h : Skew 3} {w : Fin 2 → ℂ} (z : (gen h)ᴴ *ᵥ w = 0) : Along (yar w) h.1 := by
  have s := six h
  rw [gen_of s] at z
  obtain ⟨e0, e1, e2, e3⟩ := four_star z
  refine along_of s ?_ ?_ ?_ ?_ <;> simp only [yar, ray, Matrix.cons_val]
  · linear_combination - ((w 0).re * e0 + (w 0).im * e1 + (w 1).re * e2 + (w 1).im * e3) / 2
  · linear_combination - ((w 0).im * e0 - (w 0).re * e1 - (w 1).im * e2 + (w 1).re * e3) / 2
  · linear_combination - (- (w 1).re * e0 - (w 1).im * e1 + (w 0).re * e2 + (w 0).im * e3) / 2
  · linear_combination - ((w 1).im * e0 - (w 1).re * e1 + (w 0).im * e2 - (w 0).re * e3) / 2


/-! ## The shape of the breaking -/

/-- The number g i j is the interval of two axes. -/
noncomputable def g (i j : Fin 4) : ℝ := d (Light.sign 3) i j

/-- The numbers of an idle constraint. -/
theorem numbers (i j a c : Fin 4) : form (Pi.single a 1) ((rest Λ r q i j).1 (Pi.single c 1)) =
    ((q (r i j a c)).re - (q (r i j c a)).re) / 2 - Λ * (g i a * g j c - g i c * g j a) := by
  let φ : Skew 3 →ₗ[ℝ] ℝ :=
    { toFun := fun h => form (Pi.single a 1) (h.1 (Pi.single c 1))
      map_add' := fun x y => by simp
      map_smul' := fun t x => by simp }
  have less : ∀ (x y : Skew 3) (t : ℝ), φ (x - t • y) = φ x - t * φ y := fun x y t => by
    have e : x - t • y + t • y = x := sub_add_cancel x (t • y)
    have := φ.map_add (x - t • y) (t • y)
    rw [e, φ.map_smul] at this
    exact eq_sub_of_add_eq this.symm
  have u := sign_unit (m := 3)
  have one : ∀ k m, φ (spin k m) = Light.sign 3 a * (δ a k * (Light.sign 3 m * δ m c) - δ a m * (Light.sign 3 k * δ k c)) :=
    fun k m => by
      show form (Pi.single a 1) (rot k m (Pi.single c 1)) = _
      rw [form_single, rot_apply]; simp only [turn, δ, Pi.single_apply]
  have pick : ∀ f : Fin 4 → Fin 4 → ℝ, ∑ k, ∑ m, δ a k * δ m c * f k m = f a c := fun f => by
    rw [sum_eq_single a (fun k _ h => sum_eq_zero fun m _ => by rw [δ, if_neg (Ne.symm h)]; ring) (by simp),
      sum_eq_single c (fun m _ h => by rw [δ, δ, if_neg h]; ring) (by simp), δ, δ, if_pos rfl, if_pos rfl]; ring
  show φ (rest Λ r q i j) = _
  unfold rest
  rw [less]
  simp only [map_sum, map_smul, smul_eq_mul, one]
  have s1 := pick fun k m => (2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re * Light.sign 3 a * Light.sign 3 m
  have s2 : ∑ k, ∑ m, δ a m * δ k c *
      ((2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re * Light.sign 3 a * Light.sign 3 k) =
      (2 : ℝ)⁻¹ * Light.sign 3 c * Light.sign 3 a * (q (r i j c a)).re * Light.sign 3 a * Light.sign 3 c := by
    rw [sum_comm]
    exact pick fun m k => (2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re * Light.sign 3 a * Light.sign 3 k
  have e : ∀ k m, (2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re *
      (Light.sign 3 a * (δ a k * (Light.sign 3 m * δ m c) - δ a m * (Light.sign 3 k * δ k c))) =
      δ a k * δ m c * ((2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re * Light.sign 3 a * Light.sign 3 m) -
      δ a m * δ k c * ((2 : ℝ)⁻¹ * Light.sign 3 k * Light.sign 3 m * (q (r i j k m)).re * Light.sign 3 a * Light.sign 3 k) :=
    fun k m => by ring
  simp only [e, sum_sub_distrib, s1, s2]
  have g1 : ∀ i a, g i a = Light.sign 3 a * δ a i := fun i a => by
    unfold g; rw [← d_symm]; rfl
  rw [g1, g1, g1, g1, δ_symm j c, δ_symm i c]
  have sw : ∀ j c, Light.sign 3 j * δ j c = Light.sign 3 c * δ j c := fun j c => by
    unfold δ
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  linear_combination ((q (r i j a c)).re - (q (r i j c a)).re) / 2 * (Light.sign 3 c * Light.sign 3 c * u a + u c) -
    Light.sign 3 a * Λ * δ a i * sw j c + Light.sign 3 a * Λ * δ a j * sw i c

/-- Numbers with the symmetry of a curvature that turn directions as a light
    wave does are fixed by the ray and by numbers s for the directions across
    it. -/
theorem shape {k : Fin 4 → ℝ} (k0 : 0 < k 0) {A : Fin 4 → Fin 4 → Skew 3} (al : ∀ i j, Along k (A i j).1)
    (pair : ∀ i j a c, form (Pi.single a 1) ((A i j).1 (Pi.single c 1)) = form (Pi.single i 1) ((A a c).1 (Pi.single j 1))) :
    ∃ s : Fin 4 → Fin 4 → ℝ, (∀ a c, s a c = s c a) ∧ (∀ a, s a 0 = 0) ∧ (∀ a, ∑ c, k c * s a c = 0) ∧
      ∀ i j a c, form (Pi.single a 1) ((A i j).1 (Pi.single c 1)) =
        form (Pi.single i 1) k * form (Pi.single a 1) k * s j c - form (Pi.single i 1) k * form (Pi.single c 1) k * s j a -
          form (Pi.single j 1) k * form (Pi.single a 1) k * s i c +
          form (Pi.single j 1) k * form (Pi.single c 1) k * s i a := by
  let D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j a c => form (Pi.single a 1) ((A i j).1 (Pi.single c 1))
  let κ : Fin 4 → ℝ := fun i => form (Pi.single i 1) k
  have low : ∀ i j a c, k 0 * D i j a c = κ c * D i j a 0 - κ a * D i j c 0 := fun i j a c => by
    have h := congrArg (form (Pi.single a 1)) ((al i j).2 (Pi.single c 1))
    rw [map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, form_symm k,
      form_symm _ (Pi.single c 1)] at h
    simp only [D, κ]; linear_combination h
  have P : ∀ i j a c, D i j a c = D a c i j := pair
  have ne := k0.ne'
  have zero : ∀ a, D a 0 0 0 = 0 := fun a => by
    have := (A a 0).2 (Pi.single 0 1) (Pi.single 0 1)
    simp only [D]; linarith
  refine ⟨fun a c => (k 0 ^ 2)⁻¹ * D a 0 c 0, fun a c => congrArg _ (P a 0 c 0),
    fun a => (congrArg _ (zero a)).trans (mul_zero _),
    fun a => ?_, fun i j a c => ?_⟩
  · have h := (al a 0).1
    rw [form_apply] at h
    have e : ∀ c, k c * ((k 0 ^ 2)⁻¹ * D a 0 c 0) =
        (k 0 ^ 2)⁻¹ * (Light.sign 3 c * k c * (A a 0).1 (Pi.single 0 1) c) := fun c => by
      simp only [D]; rw [form_single]; ring
    simp only [e, ← mul_sum]
    rw [h, mul_zero]
  · show D i j a c = κ i * κ a * ((k 0 ^ 2)⁻¹ * D j 0 c 0) - κ i * κ c * ((k 0 ^ 2)⁻¹ * D j 0 a 0) -
      κ j * κ a * ((k 0 ^ 2)⁻¹ * D i 0 c 0) + κ j * κ c * ((k 0 ^ 2)⁻¹ * D i 0 a 0)
    have h : k 0 ^ 2 * D i j a c = κ i * κ a * D j 0 c 0 - κ i * κ c * D j 0 a 0 - κ j * κ a * D i 0 c 0 +
        κ j * κ c * D i 0 a 0 := by
      have h1 := low i j a c
      have h2 := low a 0 i j
      have h3 := low c 0 i j
      rw [P i j a 0, P i j c 0] at h1
      rw [P a 0 i 0, P a 0 j 0] at h2
      rw [P c 0 i 0, P c 0 j 0] at h3
      linear_combination k 0 * h1 + κ c * h2 - κ a * h3
    field_simp
    linear_combination h


/-- The curvature at a reading, when a timeless state is not zero there. -/
theorem Obeys.along (C : Curved signs p l r) (O : Obeys Λ p l ψ) (q : B →ₐ[ℂ] ℂ)
    (real : ∀ i j k m, (q (r i j k m)).im = 0) :
    (∀ i j, Along (ray fun x => q (ψ (Sum.inl x))) (rest Λ r q i j).1) ∧
      ∀ i j, Along (yar fun x => q (ψ (Sum.inr x))) (rest Λ r q i j).1 := by
  have h : ∀ i j, gen (rest Λ r q i j) *ᵥ (fun x => q (ψ (Sum.inl x))) = 0 ∧
      (gen (rest Λ r q i j))ᴴ *ᵥ (fun x => q (ψ (Sum.inr x))) = 0 := fun i j => by
    have h := hold C O q real i j
    rw [exchange_apply, map_zero, map_zero, smul_zero, fromBlocks_mulVec] at h
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩
    · have := congrFun h (Sum.inl x)
      simpa [Function.comp_def] using this
    · have := congrFun h (Sum.inr x)
      simpa [Function.comp_def, neg_mulVec] using this
  exact ⟨fun i j => first_part (h i j).1, fun i j => second_part (h i j).2⟩


/-- A motion that is of the kind of a light wave for two different rays is no
    motion. -/
theorem Along.two {k k' : Fin 4 → ℝ} {A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (h : Along k A) (h' : Along k' A)
    (null : form k k = 0) (differ : form k k' ≠ 0) (k0 : k 0 ≠ 0) : A = 0 := by
  have fix : A k = 0 := by
    have := h.2 k
    rw [null, form_symm, h.1, zero_smul, zero_smul, sub_zero] at this
    exact (smul_eq_zero.mp this).resolve_left k0
  have e0 : A (Pi.single 0 1) = 0 := by
    have := h'.2 k
    rw [fix, smul_zero, form_symm k', form_symm _ k, h.1, zero_smul, sub_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left differ
  refine LinearMap.ext fun v => ?_
  have := h.2 v
  rw [e0, map_zero, LinearMap.zero_apply, zero_smul, smul_zero, sub_zero] at this
  exact (smul_eq_zero.mp this).resolve_left k0

/-- The numbers of the commutators in terms of what is left over. -/
theorem Curved.at (C : Curved signs p l r) (i j a c : Fin 4) :
    (q (r i j a c)).re = Λ * (g i a * g j c - g i c * g j a) +
      form (Pi.single a 1) ((rest Λ r q i j).1 (Pi.single c 1)) := by
  rw [numbers, C.last i j c a, map_neg, Complex.neg_re]; ring

/-- **Two rays leave the symmetry whole.** If the states of the two parts
    overlap at a reading, the commutators there are those of the symmetric
    pattern. -/
theorem Obeys.whole (C : Curved signs p l r) (O : Obeys Λ p l ψ) (q : B →ₐ[ℂ] ℂ)
    (real : ∀ i j k m, (q (r i j k m)).im = 0)
    (meet : star (fun x => q (ψ (Sum.inr x))) ⬝ᵥ (fun x => q (ψ (Sum.inl x))) ≠ 0) (i j a c : Fin 4) :
    (q (r i j a c)).re = Λ * (g i a * g j c - g i c * g j a) := by
  obtain ⟨h1, h2⟩ := O.along C q real
  have w0 : (fun x => q (ψ (Sum.inl x))) ≠ 0 := fun e => meet (by rw [e, dotProduct_zero])
  have : (rest Λ r q i j).1 = 0 := (h1 i j).two (h2 i j) (ray_null _) (fun e => meet (by
    have := overlap (fun x => q (ψ (Sum.inl x))) fun x => q (ψ (Sum.inr x))
    rw [e, mul_zero] at this
    exact Complex.normSq_eq_zero.mp this.symm)) (ray_later w0).ne'
  rw [Curved.at (Λ := Λ) C, this]; simp

/-- The numbers of a wave. The ray k and the profile s are given. -/
def bump (k : Fin 4 → ℝ) (s : Fin 4 → Fin 4 → ℝ) (i j a c : Fin 4) : ℝ :=
  k i * k a * s j c - k i * k c * s j a - k j * k a * s i c + k j * k c * s i a

/-- The ray with the signs of the interval. -/
noncomputable def low (k : Fin 4 → ℝ) (i : Fin 4) : ℝ := Light.sign 3 i * k i

/-- Ricci's numbers for a symmetric pattern and a wave. -/
theorem ricci_wave {k : Fin 4 → ℝ} {s : Fin 4 → Fin 4 → ℝ} (null : form k k = 0) (symm : ∀ a c, s a c = s c a)
    (across : ∀ a, ∑ c, k c * s a c = 0) (j c : Fin 4) :
    ∑ i, Light.sign 3 i * (Λ * (g i i * g j c - g i c * g j i) + bump (low k) s i j i c) =
      3 * Λ * g j c + (∑ i, Light.sign 3 i * s i i) * (low k j * low k c) := by
  have u := sign_unit (m := 3)
  have t1 : ∑ i, Light.sign 3 i * g i i = 4 := by
    simp only [g, d_self, u]; simp
  have t2 : ∑ i, Light.sign 3 i * (g i c * g j i) = g j c := by
    rw [sum_eq_single c (fun i _ h => by unfold g; rw [d_ne h]; ring) (by simp)]
    unfold g; rw [d_self]; linear_combination d (Light.sign 3) j c * u c
  have t3 : ∑ i, Light.sign 3 i * (low k i * low k i) = 0 := by
    rw [← null, form_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [low]; linear_combination (Light.sign 3 i * k i * k i) * u i
  have t4 : ∀ a, ∑ i, Light.sign 3 i * (low k i * s a i) = 0 := fun a => by
    rw [← across a]
    refine sum_congr rfl fun i _ => ?_
    rw [low]; linear_combination (k i * s a i) * u i
  have ex : ∀ i, Light.sign 3 i * (Λ * (g i i * g j c - g i c * g j i) + bump (low k) s i j i c) =
      Λ * g j c * (Light.sign 3 i * g i i) - Λ * (Light.sign 3 i * (g i c * g j i)) +
      s j c * (Light.sign 3 i * (low k i * low k i)) - low k c * (Light.sign 3 i * (low k i * s j i)) -
      low k j * (Light.sign 3 i * (low k i * s c i)) + low k j * low k c * (Light.sign 3 i * s i i) := fun i => by
    rw [bump, symm c i]; ring
  simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, t1, t2, t3, t4]
  ring

/-- **What can break the symmetry is a wave at the speed of light, and it
    obeys Einstein's equations.** Take a state of the pair that obeys all
    timeless constraints, and a reading at which it is not zero. There is a
    light ray k and there are numbers s for the directions across it, such
    that the commutators at that reading are those of the symmetric pattern
    and a wave along k with the profile s. Ricci's numbers are those of empty
    spacetime with the cosmological constant 3Λ, and at most of light that
    travels along k. -/
theorem Obeys.wave (C : Curved signs p l r) (O : Obeys Λ p l ψ) (q : B →ₐ[ℂ] ℂ)
    (real : ∀ i j k m, (q (r i j k m)).im = 0) (alive : ∃ x, q (ψ x) ≠ 0) :
    ∃ (k : Fin 4 → ℝ) (s : Fin 4 → Fin 4 → ℝ), 0 < k 0 ∧ form k k = 0 ∧
      (∀ a c, s a c = s c a) ∧ (∀ a, s a 0 = 0) ∧ (∀ a, ∑ c, k c * s a c = 0) ∧
      (∀ i j a c, (q (r i j a c)).re = Λ * (g i a * g j c - g i c * g j a) + bump (low k) s i j a c) ∧
      ∀ j c, (q (ricci signs r j c)).re = 3 * Λ * g j c +
        (∑ i, Light.sign 3 i * s i i) * (low k j * low k c) := by
  obtain ⟨h1, h2⟩ := O.along C q real
  obtain ⟨k, k0, null, al⟩ : ∃ k : Fin 4 → ℝ, 0 < k 0 ∧ form k k = 0 ∧ ∀ i j, Along k (rest Λ r q i j).1 := by
    obtain ⟨x | x, hx⟩ := alive
    · have ne : (fun x => q (ψ (Sum.inl x))) ≠ 0 := fun e => hx (congrFun e x)
      exact ⟨_, ray_later ne, ray_null _, h1⟩
    · have ne : (fun x => q (ψ (Sum.inr x))) ≠ 0 := fun e => hx (congrFun e x)
      exact ⟨_, yar_later ne, yar_null _, h2⟩
  have g' : ∀ i j, g i j = g j i := fun i j => d_symm _ _ _
  obtain ⟨s, symm, s0, across, sh⟩ := shape k0 al fun i j a c => by
    have e1 := Curved.at (Λ := Λ) (q := q) C i j a c
    have e2 := Curved.at (Λ := Λ) (q := q) C a c i j
    rw [C.pairs i j a c] at e1
    rw [g' a i, g' c j, g' a j, g' c i] at e2
    linear_combination e2 - e1
  have full : ∀ i j a c, (q (r i j a c)).re = Λ * (g i a * g j c - g i c * g j a) + bump (low k) s i j a c :=
    fun i j a c => by
      rw [Curved.at (Λ := Λ) (q := q) C i j a c, sh i j a c]
      simp only [form_single, bump, low]
  refine ⟨k, s, k0, null, symm, s0, across, full, fun j c => ?_⟩
  rw [← ricci_wave null symm across]
  unfold ricci
  rw [map_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, show q (sg B signs i) = (Light.sign 3 i : ℂ) from AlgHom.commutes _ _, Complex.re_ofReal_mul, full]

#print axioms hold
#print axioms overlap
#print axioms first_part
#print axioms second_part
#print axioms shape
#print axioms Obeys.along
#print axioms Obeys.whole
#print axioms Obeys.wave
end Timeless
