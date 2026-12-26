import Pull

/- What one part of the pair carries: its momentum in each direction, carried
   along each direction, and how much of it leaves a point. -/
namespace Load
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Pull
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B] {bar : B →+* B}
  {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B} {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B}

/-! ## One part -/

/-- The product of two states of a part. -/
def dot (bar : B →+* B) (φ χ : Fin 2 → B) : B := ∑ x, bar (φ x) * χ x
/-- What the momentum in the direction a carries along the direction b. -/
def carry (bar : B →+* B) (p : Fin 4 → Derivation ℂ B B) (s : Fin 4 → Matrix (Fin 2) (Fin 2) B) (φ : Fin 2 → B) (b a : Fin 4) : B :=
  dot bar φ (s b *ᵥ fun y => p a (φ y))

variable {s t : Fin 4 → Matrix (Fin 2) (Fin 2) B} {φ χ : Fin 2 → B}

theorem dot_back (S : Conjugate bar p l) (φ χ : Fin 2 → B) : bar (dot bar φ χ) = dot bar χ φ := by
  simp only [dot, map_sum, map_mul, S.back]
  exact sum_congr rfl fun x _ => mul_comm _ _
theorem dot_her (S : Conjugate bar p l) {M : Matrix (Fin 2) (Fin 2) B} (h : ∀ x y, bar (M x y) = M y x) (φ χ : Fin 2 → B) :
    bar (dot bar φ (M *ᵥ χ)) = dot bar χ (M *ᵥ φ) := by
  simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, S.back, h]; ring
theorem dot_step (S : Conjugate bar p l) {M : Matrix (Fin 2) (Fin 2) B} (a : Fin 4) (fix : ∀ x y, p a (M x y) = 0) (φ χ : Fin 2 → B) :
    p a (dot bar φ (M *ᵥ χ)) = dot bar (fun x => p a (φ x)) (M *ᵥ χ) + dot bar φ (M *ᵥ fun x => p a (χ x)) := by
  simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, Derivation.leibniz, S.steps, fix, smul_eq_mul]; ring
omit [Algebra ℂ B] in
theorem dot_sum (φ : Fin 2 → B) (f : Fin 4 → B) (v : Fin 4 → Fin 2 → B) :
    dot bar φ (fun x => ∑ b, f b * v b x) = ∑ b, f b * dot bar φ (v b) := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun x _ => by ring

theorem real_sign (S : Conjugate bar p l) (b : Fin 4) : bar (sg B signs b) = sg B signs b := by
  unfold sg; rw [S.num]; simp [signs]

/-- What leaves a part, carried along the four directions together. -/
theorem leaves (S : Conjugate bar p l) (C : Curved signs p l r) (h : Half l s t φ) (her : ∀ b x y, bar (s b x y) = s b y x)
    (fix : ∀ a b x y, p a (s b x y) = 0) {μ : B} (fix' : ∀ a, p a μ = 0)
    (h1 : ∀ x, ∑ b, sg B signs b * (s b *ᵥ fun y => p b (φ y)) x = μ * χ x) (a : Fin 4) :
    ∑ b, sg B signs b * p b (carry bar p s φ b a - bar (carry bar p s φ b a)) =
      (μ * dot bar φ (fun x => p a (χ x)) + bar μ * dot bar χ fun x => p a (φ x)) -
        bar (μ * dot bar φ (fun x => p a (χ x)) + bar μ * dot bar χ fun x => p a (φ x)) := by
  -- the change of the state in the direction a obeys the constraint up to the curvature
  have moved : ∀ x, ∑ b, sg B signs b * (s b *ᵥ fun y => p b (p a (φ y))) x =
      μ * p a (χ x) - algebraMap ℂ B 2⁻¹ * ∑ c, sg B signs c * ricci signs r a c * (s c *ᵥ φ) x := fun x => by
    have e := congrArg (p a) (h1 x)
    rw [Derivation.leibniz, fix', smul_zero, add_zero, smul_eq_mul, map_sum] at e
    have e1 : ∀ b, p a (sg B signs b * (s b *ᵥ fun y => p b (φ y)) x) = sg B signs b * (s b *ᵥ fun y => p a (p b (φ y))) x := fun b => by
      rw [Derivation.leibniz, Curve.still, smul_zero, add_zero, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, fix, mul_zero, add_zero, smul_eq_mul]
    simp only [e1] at e
    have m := meets C h a x
    have e2 : ∀ b, sg B signs b * (s b *ᵥ fun y => com (p b) (p a) (φ y)) x = sg B signs b * (s b *ᵥ fun y => p b (p a (φ y))) x -
        sg B signs b * (s b *ᵥ fun y => p a (p b (φ y))) x := fun b => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, com_apply]; ring
    simp only [e2, sum_sub_distrib] at m
    linear_combination m + e
  let R : B := algebraMap ℂ B 2⁻¹ * ∑ c, sg B signs c * ricci signs r a c * dot bar φ (s c *ᵥ φ)
  have hR : bar R = R := by
    have rr : ∀ c, bar (ricci signs r a c) = ricci signs r a c := fun c => by
      unfold ricci; simp only [map_sum, map_mul, real_sign S, S.real C]
    simp only [R, map_mul, map_sum, real_sign S, rr, dot_her S (her _), S.num]
    simp
  let Y : B := ∑ b, sg B signs b * p b (carry bar p s φ b a)
  have hY : Y = bar μ * dot bar χ (fun x => p a (φ x)) + (μ * dot bar φ (fun x => p a (χ x)) - R) := by
    have e : ∀ b, sg B signs b * p b (carry bar p s φ b a) = sg B signs b * dot bar (fun x => p b (φ x)) (s b *ᵥ fun y => p a (φ y)) +
        sg B signs b * dot bar φ (s b *ᵥ fun y => p b (p a (φ y))) := fun b => by
      rw [carry, dot_step S b (fix b b), mul_add]
    simp only [Y, e, sum_add_distrib]
    congr 1
    · have : ∑ b, sg B signs b * dot bar (fun x => p a (φ x)) (s b *ᵥ fun y => p b (φ y)) = μ * dot bar (fun x => p a (φ x)) χ := by
        rw [← dot_sum]; simp only [h1]
        simp only [dot, mul_sum]; exact sum_congr rfl fun x _ => by ring
      have := congrArg bar this
      simp only [map_sum, map_mul, real_sign S, dot_her S (her _), dot_back S] at this
      exact this
    · rw [← dot_sum]; simp only [moved, R]
      simp only [dot, Fin.sum_univ_two, Fin.sum_univ_four]; ring
  have hb : ∑ b, sg B signs b * p b (bar (carry bar p s φ b a)) = bar Y := by
    simp only [Y, map_sum, map_mul, real_sign S, S.steps]
  simp only [map_sub, mul_sub, sum_sub_distrib]
  rw [hb]
  show Y - bar Y = _
  rw [hY]
  simp only [map_add, map_sub, map_mul, hR, S.back]; ring

/-- What leaves a part when the momentum of all directions together is counted. -/
theorem leaves_too (S : Conjugate bar p l) (C : Curved signs p l r) (h : Half l s t φ) (her : ∀ b x y, bar (s b x y) = s b y x)
    (fix : ∀ a b x y, p a (s b x y) = 0) {μ ν : B} (fix' : ∀ a, p a μ = 0)
    (h1 : ∀ x, ∑ b, sg B signs b * (s b *ᵥ fun y => p b (φ y)) x = μ * χ x)
    (h2 : ∀ x, ∑ b, sg B signs b * (t b *ᵥ fun y => p b (χ y)) x = ν * φ x) (b : Fin 4) :
    ∑ a, sg B signs a * p a (carry bar p s φ b a - bar (carry bar p s φ b a)) = (μ * ν - bar (μ * ν)) * dot bar φ (s b *ᵥ φ) := by
  let Y : B := ∑ a, sg B signs a * p a (carry bar p s φ b a)
  let Z : B := ∑ a, sg B signs a * dot bar (fun x => p a (φ x)) (s b *ᵥ fun y => p a (φ y))
  have hZ : bar Z = Z := by simp only [Z, map_sum, map_mul, real_sign S, dot_her S (her _)]
  have rt : bar (total signs r) = total signs r := by
    unfold total ricci; simp only [map_sum, map_mul, real_sign S, S.real C]
  have hY : Y = Z + (μ * ν - algebraMap ℂ B 4⁻¹ * total signs r) * dot bar φ (s b *ᵥ φ) := by
    have e : ∀ a, sg B signs a * p a (carry bar p s φ b a) = sg B signs a * dot bar (fun x => p a (φ x)) (s b *ᵥ fun y => p a (φ y)) +
        sg B signs a * dot bar φ (s b *ᵥ fun y => p a (p a (φ y))) := fun a => by
      rw [carry, dot_step S a (fix a b), mul_add]
    simp only [Y, e, sum_add_distrib]
    congr 1
    have q := second C h fix fix' h1 h2
    calc _ = dot bar φ (s b *ᵥ all p φ) := by
          simp only [all, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]; ring
      _ = _ := by
          rw [show all p φ = _ from funext q]
          simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hb : ∑ a, sg B signs a * p a (bar (carry bar p s φ b a)) = bar Y := by
    simp only [Y, map_sum, map_mul, real_sign S, S.steps]
  simp only [map_sub, mul_sub, sum_sub_distrib]
  rw [hb]
  show Y - bar Y = _
  rw [hY]
  have q4 : bar (algebraMap ℂ B 4⁻¹) = algebraMap ℂ B 4⁻¹ := by rw [S.num]; simp
  simp only [map_add, map_sub, map_mul, hZ, rt, q4, dot_her S (her _)]; ring

#print axioms leaves
#print axioms leaves_too
end Load
