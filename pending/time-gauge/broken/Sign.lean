import Timeless

/- The sign of the curvature decides whether the symmetry can be broken. The
   functions of the readings now have a complex conjugate, and they are
   determined by their values. -/
namespace Sign
open Finset Matrix Table Bend Curve Model Exchange Four Timeless
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B]
  {Λ : ℝ} {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B}
  {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B} {ψ : Fin 2 ⊕ Fin 2 → B}

/-- A reading is real if a function and its conjugate have conjugate values
    there. -/
def Actual (bar : B →+* B) (q : B →ₐ[ℂ] ℂ) : Prop := ∀ b, q (bar b) = star (q b)

/-- The functions have conjugates, shifts of the clocks are real, and a
    function is zero if it is zero at all real readings. -/
structure Conjugate (bar : B →+* B) (p : Fin 4 → Derivation ℂ B B) (l : Fin 4 → Fin 4 → Derivation ℂ B B) : Prop where
  num : ∀ c : ℂ, bar (algebraMap ℂ B c) = algebraMap ℂ B (star c)
  back : ∀ b, bar (bar b) = b
  steps : ∀ i b, p i (bar b) = bar (p i b)
  spins : ∀ i j b, l i j (bar b) = bar (l i j b)
  values : ∀ b, (∀ q, Actual bar q → q b = 0) → b = 0

variable {bar : B →+* B}

/-- The commutators have real numbers. -/
theorem Conjugate.real (S : Conjugate bar p l) (C : Curved signs p l r) (i j k m : Fin 4) : bar (r i j k m) = r i j k m := by
  have sb : ∀ k, bar (sg B signs k) = sg B signs k := fun k => by
    unfold sg; rw [S.num]; simp [signs]
  have e : mix l (fun k m => sg B signs k * sg B signs m * bar (r i j k m)) =
      mix l fun k m => sg B signs k * sg B signs m * r i j k m := by
    rw [← C.bend]
    refine Derivation.ext fun b => ?_
    have h : com (p i) (p j) b = bar (com (p i) (p j) (bar b)) := by
      rw [com_apply, com_apply, S.steps, S.steps, S.steps, S.steps, ← map_sub, S.back]
    rw [h, C.bend, mix_apply, mix_apply, map_mul, S.num, map_sum]
    congr 1
    · simp
    · refine sum_congr rfl fun k _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, map_mul, sb, sb, S.spins, S.back]
  have h := C.zero (w := fun k m => sg B signs k * sg B signs m * (bar (r i j k m) - r i j k m)) (fun k m => by
    show _ * (bar (r i j k m) - r i j k m) = -(_ * (bar (r i j m k) - r i j m k))
    rw [C.last i j k m, map_neg]; ring) (by
      have e' : (fun k m => sg B signs k * sg B signs m * (bar (r i j k m) - r i j k m)) =
          (fun k m => sg B signs k * sg B signs m * bar (r i j k m)) + -fun k m => sg B signs k * sg B signs m * r i j k m := by
        funext k m; simp only [Pi.add_apply, Pi.neg_apply]; ring
      rw [e', mix_add, mix_neg, e, add_neg_cancel]) k m
  exact sub_eq_zero.mp (C.down h)

theorem Conjugate.value (S : Conjugate bar p l) (C : Curved signs p l r) {q : B →ₐ[ℂ] ℂ} (hq : Actual bar q)
    (i j k m : Fin 4) : (q (r i j k m)).im = 0 := by
  have := hq (r i j k m)
  rw [S.real C] at this
  exact Complex.conj_eq_iff_im.mp this.symm

/-- The matrix of a later direction between two equal states. -/
theorem between_pauli (z : Fin 2 → ℂ) (i : Fin 4) :
    ∑ x, ∑ y, star (z x) * (pauli (Pi.single i 1) x y * z y) = ((2 * form (Pi.single i 1) (yar z) : ℝ) : ℂ) := by
  rw [pauli_her, form_four]
  refine Complex.ext ((?_ : _ = _).trans (Complex.ofReal_re _).symm) ((?_ : _ = _).trans (Complex.ofReal_im _).symm) <;>
    fin_cases i <;> simp [her, yar, ray, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem between_rev (w : Fin 2 → ℂ) (i : Fin 4) :
    ∑ x, ∑ y, star (rev (Pi.single i 1) x y) * star (w y) * w x = ((2 * form (Pi.single i 1) (ray w) : ℝ) : ℂ) := by
  show ∑ x, ∑ y, star (ver _ _ _ _ x y) * star (w y) * w x = _
  rw [form_four]
  refine Complex.ext ((?_ : _ = _).trans (Complex.ofReal_re _).symm) ((?_ : _ = _).trans (Complex.ofReal_im _).symm) <;>
    fin_cases i <;> simp [ver, ray, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- **Where the symmetry is broken, each part determines the ray of the
    other.** -/
theorem calm (S : Conjugate bar p l) (C : Curved signs p l r) (O : Obeys Λ p l ψ) {q : B →ₐ[ℂ] ℂ} (hq : Actual bar q)
    {i j a c : Fin 4} (broken : (q (r i j a c)).re ≠ Λ * (g i a * g j c - g i c * g j a)) :
    yar (fun x => q (ψ (Sum.inr x))) + (Λ / 4) • ray (fun x => q (ψ (Sum.inl x))) = 0 := by
  let o : B := ∑ x, bar (ψ (Sum.inr x)) * ψ (Sum.inl x)
  let dev : B := r i j a c - algebraMap ℂ B (Λ * (g i a * g j c - g i c * g j a) : ℝ)
  have at_o : ∀ q, Actual bar q → q o = star (fun x => q (ψ (Sum.inr x))) ⬝ᵥ fun x => q (ψ (Sum.inl x)) := fun q hq => by
    simp only [o, map_sum, map_mul, dotProduct]
    exact sum_congr rfl fun x _ => by rw [hq]; rfl
  have at_dev : ∀ q, Actual bar q → q dev = ((q (r i j a c)).re - Λ * (g i a * g j c - g i c * g j a) : ℝ) := fun q hq => by
    simp only [dev, map_sub, AlgHom.commutes]
    rw [show q (r i j a c) = ((q (r i j a c)).re : ℂ) from Complex.ext rfl (by rw [S.value C hq]; simp)]
    simp
  have key : ∀ q, Actual bar q → q o ≠ 0 → q dev = 0 := fun q hq ne => by
    rw [at_dev q hq, O.whole C q (S.value C hq) (by rwa [← at_o q hq]), sub_self]; simp
  have prod : dev * o = 0 := S.values _ fun q hq => by
    rw [map_mul]
    by_cases h : q o = 0
    · rw [h, mul_zero]
    · rw [key q hq h, zero_mul]
  have dev0 : q dev ≠ 0 := by
    rw [at_dev q hq]
    exact_mod_cast sub_ne_zero.mpr broken
  have o0 : q o = 0 := by_contra fun h => dev0 (key q hq h)
  -- so no shift changes the overlap
  have flat : ∀ v, q (p v o) = 0 := fun v => by
    have h := congrArg (fun b => q (p v b)) prod
    simp only [Derivation.leibniz, map_add, map_zero, smul_eq_mul, map_mul, o0, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left dev0
  have change : ∀ v, q (p v o) = -((2 * form (Pi.single v 1) (yar (fun x => q (ψ (Sum.inr x))) +
      (Λ / 4) • ray (fun x => q (ψ (Sum.inl x)))) : ℝ) : ℂ) := fun v => by
    have h1 : ∀ x, q (p v (ψ (Sum.inl x))) = - ∑ y, pauli (Pi.single v 1) x y * q (ψ (Sum.inr y)) := fun x => by
      rw [eq_neg_of_add_eq_zero_left (O.steps v (Sum.inl x)), map_neg]
      simp [act, step, exchange_apply]
    have h2 : ∀ x, q (p v (bar (ψ (Sum.inr x)))) =
        - ∑ y, star ((Λ / 4 : ℝ) * rev (Pi.single v 1) x y) * star (q (ψ (Sum.inl y))) := fun x => by
      rw [S.steps, hq, eq_neg_of_add_eq_zero_left (O.steps v (Sum.inr x)), map_neg, star_neg]
      simp [act, step, exchange_apply]
    have e : q (p v o) = ∑ x, (star (q (ψ (Sum.inr x))) * q (p v (ψ (Sum.inl x))) +
        q (ψ (Sum.inl x)) * q (p v (bar (ψ (Sum.inr x))))) := by
      simp only [o, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      exact sum_congr rfl fun x _ => by rw [hq]
    have b1 := between_pauli (fun x => q (ψ (Sum.inr x))) v
    have b2 := between_rev (fun x => q (ψ (Sum.inl x))) v
    rw [e, map_add, map_smul, smul_eq_mul]
    simp only [h1, h2, mul_neg, sum_add_distrib, sum_neg_distrib, mul_sum]
    have b3 : ∑ x, ∑ y, q (ψ (Sum.inl x)) * (star ((Λ / 4 : ℝ) * rev (Pi.single v 1) x y) * star (q (ψ (Sum.inl y)))) =
        (Λ / 4 : ℝ) * ∑ x, ∑ y, star (rev (Pi.single v 1) x y) * star (q (ψ (Sum.inl y))) * q (ψ (Sum.inl x)) := by
      simp only [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
    rw [b1, b3, b2]
    push_cast; ring
  have zero : ∀ v, form (Pi.single v 1) (yar (fun x => q (ψ (Sum.inr x))) +
      (Λ / 4) • ray (fun x => q (ψ (Sum.inl x)))) = 0 := fun v => by
    have h := (change v).symm.trans (flat v)
    rw [neg_eq_zero, Complex.ofReal_eq_zero] at h
    linarith
  funext v
  have h := zero v
  rw [form_single] at h
  exact (mul_eq_zero.mp h).resolve_left fun e => by
    have := sign_unit (m := 3) v
    rw [e, zero_mul] at this; exact zero_ne_one this

/-- **Positive curvature: the symmetry cannot be broken.** If the pair has a
    timeless state, the commutators are those of the symmetric pattern at
    every reading at which the state is not zero. -/
theorem positive (S : Conjugate bar p l) (C : Curved signs p l r) (O : Obeys Λ p l ψ) (pos : 0 < Λ) {q : B →ₐ[ℂ] ℂ}
    (hq : Actual bar q) (alive : ∃ x, q (ψ x) ≠ 0) (i j a c : Fin 4) :
    (q (r i j a c)).re = Λ * (g i a * g j c - g i c * g j a) := by
  by_contra broken
  have h := congrFun (calm S C O hq broken) 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
  have n : ∀ w : Fin 2 → ℂ, 0 ≤ ray w 0 := fun w => by simp only [ray, Matrix.cons_val]; positivity
  have n' : ∀ w : Fin 2 → ℂ, 0 ≤ yar w 0 := n
  have a1 := n' fun x => q (ψ (Sum.inr x))
  have a2 := mul_nonneg (by positivity : 0 ≤ Λ / 4) (n fun x => q (ψ (Sum.inl x)))
  obtain ⟨x | x, hx⟩ := alive
  · have := mul_pos (by positivity : 0 < Λ / 4) (ray_later (w := fun x => q (ψ (Sum.inl x))) fun e => hx (congrFun e x))
    linarith
  · have := yar_later (w := fun x => q (ψ (Sum.inr x))) fun e => hx (congrFun e x)
    linarith

/-- **No curvature: nothing is exchanged.** Where the symmetry is broken, the
    excitation is in the first part. -/
theorem flat (S : Conjugate bar p l) (C : Curved signs p l r) (O : Obeys 0 p l ψ) {q : B →ₐ[ℂ] ℂ}
    (hq : Actual bar q) {i j a c : Fin 4} (broken : (q (r i j a c)).re ≠ 0) (x : Fin 2) : q (ψ (Sum.inr x)) = 0 := by
  have h := congrFun (calm S C O hq (i := i) (j := j) (a := a) (c := c) (by simpa using broken)) 0
  simp only [zero_div, zero_smul, add_zero, Pi.zero_apply] at h
  by_contra ne
  exact (yar_later (w := fun x => q (ψ (Sum.inr x))) fun e => ne (congrFun e x)).ne' h

#print axioms Conjugate.real
#print axioms calm
#print axioms positive
#print axioms flat
end Sign
