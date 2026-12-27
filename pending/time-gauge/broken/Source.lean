import Timeless

/- Where matter enters. The pattern of commutators conserves Einstein's
   numbers. If in addition light is focused in proportion to the energy that
   it meets, Einstein's equations hold in full. -/
namespace Source
open Finset Table Bend Curve Timeless
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B]
  {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B} {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B}

/-- The sum of the numbers S along a direction v. -/
noncomputable def beam (S : Fin 4 → Fin 4 → B) (v : Fin 4 → ℝ) : B :=
  ∑ a, ∑ c, algebraMap ℂ B ((v a * v c : ℝ) : ℂ) * S a c

theorem half_cancel {b : B} (h : 2 * b = 0) : b = 0 := by
  have := two (K := ℂ) (B := B)
  linear_combination (algebraMap ℂ B 2⁻¹) * h - b * this

/-- Numbers that vanish along every light ray are a multiple of the interval. -/
theorem light_only {S : Fin 4 → Fin 4 → B} (symm : ∀ a c, S a c = S c a)
    (h : ∀ v : Fin 4 → ℝ, form v v = 0 → beam S v = 0) (a c : Fin 4) :
    S a c = S 0 0 * algebraMap ℂ B (d signs a c) := by
  have ax : ∀ x y z t : ℝ, t * t = x * x + y * y + z * z →
      algebraMap ℂ B (t * t) * S 0 0 + algebraMap ℂ B (x * x) * S 1 1 + algebraMap ℂ B (y * y) * S 2 2 +
        algebraMap ℂ B (z * z) * S 3 3 + 2 * (algebraMap ℂ B (t * x) * S 0 1 + algebraMap ℂ B (t * y) * S 0 2 +
        algebraMap ℂ B (t * z) * S 0 3 + algebraMap ℂ B (x * y) * S 1 2 + algebraMap ℂ B (x * z) * S 1 3 +
        algebraMap ℂ B (y * z) * S 2 3) = 0 := fun x y z t e => by
    have := h ![t, x, y, z] (by rw [form_four]; simp only [Matrix.cons_val]; linarith)
    unfold beam at this
    simp only [Fin.sum_univ_four, Matrix.cons_val, Complex.ofReal_mul] at this
    rw [symm 1 0, symm 2 0, symm 3 0, symm 2 1, symm 3 1, symm 3 2] at this
    simp only [map_mul] at this ⊢
    linear_combination this
  have px := ax 1 0 0 1 (by norm_num)
  have mx := ax (-1) 0 0 1 (by norm_num)
  have py := ax 0 1 0 1 (by norm_num)
  have my := ax 0 (-1) 0 1 (by norm_num)
  have pz := ax 0 0 1 1 (by norm_num)
  have mz := ax 0 0 (-1) 1 (by norm_num)
  have xy := ax 3 4 0 5 (by norm_num)
  have xz := ax 3 0 4 5 (by norm_num)
  have yz := ax 0 3 4 5 (by norm_num)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_ofNat, map_mul, map_one, map_zero,
    map_neg, map_ofNat] at px mx py my pz mz xy xz yz
  have h01 : S 0 1 = 0 := half_cancel (half_cancel (by linear_combination px - mx))
  have h02 : S 0 2 = 0 := half_cancel (half_cancel (by linear_combination py - my))
  have h03 : S 0 3 = 0 := half_cancel (half_cancel (by linear_combination pz - mz))
  have h11 : S 1 1 = - S 0 0 := by linear_combination px - 2 * h01
  have h22 : S 2 2 = - S 0 0 := by linear_combination py - 2 * h02
  have h33 : S 3 3 = - S 0 0 := by linear_combination pz - 2 * h03
  have third : ∀ b : B, 3 * b = 0 → b = 0 := fun b e => by
    have t : algebraMap ℂ B 3⁻¹ * 3 = 1 := by
      rw [← map_ofNat (algebraMap ℂ B) 3, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    linear_combination (algebraMap ℂ B 3⁻¹) * e - b * t
  have h12 : S 1 2 = 0 := third _ (half_cancel (half_cancel (half_cancel (by
    linear_combination xy - 9 * h11 - 16 * h22 - 30 * h01 - 40 * h02))))
  have h13 : S 1 3 = 0 := third _ (half_cancel (half_cancel (half_cancel (by
    linear_combination xz - 9 * h11 - 16 * h33 - 30 * h01 - 40 * h03))))
  have h23 : S 2 3 = 0 := third _ (half_cancel (half_cancel (half_cancel (by
    linear_combination yz - 9 * h22 - 16 * h33 - 30 * h02 - 40 * h03))))
  have s0 : signs 0 = 1 := by simp [signs, show Light.sign 3 0 = 1 from rfl]
  have s1 : signs 1 = -1 := by simp [signs, show Light.sign 3 1 = -1 from rfl]
  have s2 : signs 2 = -1 := by simp [signs, show Light.sign 3 2 = -1 from rfl]
  have s3 : signs 3 = -1 := by simp [signs, show Light.sign 3 3 = -1 from rfl]
  by_cases e : a = c
  · subst e
    rw [d_self]
    fin_cases a
    · show S 0 0 = S 0 0 * algebraMap ℂ B (signs 0); rw [s0, map_one, mul_one]
    · show S 1 1 = S 0 0 * algebraMap ℂ B (signs 1); rw [s1, map_neg, map_one, h11]; ring
    · show S 2 2 = S 0 0 * algebraMap ℂ B (signs 2); rw [s2, map_neg, map_one, h22]; ring
    · show S 3 3 = S 0 0 * algebraMap ℂ B (signs 3); rw [s3, map_neg, map_one, h33]; ring
  · rw [d_ne e, map_zero, mul_zero]
    have all : ∀ a c, a < c → S a c = 0 := fun a c l => by
      fin_cases a <;> fin_cases c <;> first | exact absurd l (by decide) | assumption
    rcases lt_or_gt_of_ne e with l | l
    · exact all a c l
    · rw [symm]; exact all c a l

/-- **Matter.** Let T be numbers that are conserved, such as the energy and the
    momentum of matter. If Ricci's numbers along each light ray are those of
    T, then Einstein's equations hold in all directions, with a cosmological
    term c that no interacting constraint changes. -/
theorem matter (C : Curved signs p l r) {T : Fin 4 → Fin 4 → B} (symm : ∀ a c, T a c = T c a)
    (conserved : ∀ a, ∑ b, sg B signs b * p b (T a b) = 0)
    (light : ∀ v : Fin 4 → ℝ, form v v = 0 → beam (ricci signs r) v = beam T v) :
    ∃ c : B, (∀ i, p i c = 0) ∧ ∀ a b, einstein signs r a b + c * algebraMap ℂ B (d signs a b) = T a b := by
  have key := light_only (S := fun a c => ricci signs r a c - T a c)
    (fun a c => by show _ - _ = _ - _; rw [C.ricci_symm a c, symm a c]) fun v hv => by
      have := light v hv
      unfold beam at this ⊢
      simp only [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr this
  let f : B := ricci signs r 0 0 - T 0 0
  let c : B := algebraMap ℂ B 2⁻¹ * total signs r - f
  have eq : ∀ a b, einstein signs r a b + c * algebraMap ℂ B (d signs a b) = T a b := fun a b => by
    have : ricci signs r a b - T a b = f * algebraMap ℂ B (d signs a b) := key a b
    unfold einstein
    linear_combination this
  refine ⟨c, fun a => ?_, eq⟩
  have h : ∑ b, sg B signs b * p b (c * algebraMap ℂ B (d signs a b)) = 0 := by
    have e : ∀ b, sg B signs b * p b (c * algebraMap ℂ B (d signs a b)) =
        sg B signs b * p b (T a b) - sg B signs b * p b (einstein signs r a b) := fun b => by
      rw [← eq a b, map_add]; ring
    simp only [e, sum_sub_distrib]
    rw [conserved, C.conserved, sub_zero]
  rw [sum_eq_single a (fun b _ n => by rw [d_ne (Ne.symm n), map_zero, mul_zero, map_zero, mul_zero]) (by simp), d_self,
    Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add, smul_eq_mul] at h
  have s := C.clocks.sg_sq a
  unfold sg at h s
  linear_combination h - p a c * s

#print axioms light_only
#print axioms matter
end Source
