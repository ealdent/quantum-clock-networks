import Flow
import Source

/- What the curvature does to one part of the pair, and the equation of second
   order that each part obeys by itself. -/
namespace Pull
open Finset Matrix Table Bend Curve Model Exchange Four Timeless
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B]
  {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B} {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B}

/-- The interval as a function of the reading. -/
noncomputable def g (B : Type*) [CommRing B] [Algebra ℂ B] (i j : Fin 4) : B := algebraMap ℂ B (d signs i j)

theorem g_eq (i j : Fin 4) : g B i j = if j = i then sg B signs j else 0 := One.d_signs i j
theorem g_symm (i j : Fin 4) : g B i j = g B j i := by
  rw [g_eq, g_eq]
  by_cases h : i = j
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]
theorem unit (i : Fin 4) : sg B signs i * sg B signs i = 1 := One.sg_unit i
theorem pick (f : Fin 4 → B) (b : Fin 4) : ∑ c, sg B signs c * f c * g B c b = f b := by
  rw [sum_eq_single b (fun c _ h => by rw [g_eq, if_neg (Ne.symm h), mul_zero]) (by simp), g_eq, if_pos rfl]
  linear_combination f b * unit (B := B) b

/-- One part of the pair. The matrices s lead from this part to the other, and
    the matrices t lead back. The idle constraints act on the part through
    both. -/
structure Half (l : Fin 4 → Fin 4 → Derivation ℂ B B) (s t : Fin 4 → Matrix (Fin 2) (Fin 2) B) (φ : Fin 2 → B) : Prop where
  st : ∀ i j, s i * t j + s j * t i = (2 * g B i j) • 1
  ts : ∀ i j, t i * s j + t j * s i = (2 * g B i j) • 1
  spins : ∀ i j x, l i j (φ x) = -(algebraMap ℂ B 4⁻¹ * ((t i * s j - t j * s i) *ᵥ φ) x)

variable {s t : Fin 4 → Matrix (Fin 2) (Fin 2) B} {φ χ : Fin 2 → B}

/-- Three directions in turn, contracted with the curvature, give Ricci's
    numbers. -/
theorem three (C : Curved signs p l r) (h : Half l s t φ) (a : Fin 4) (x : Fin 2) :
    ∑ b, ∑ k, ∑ c, sg B signs b * sg B signs k * sg B signs c * r b a k c * ((s b * t k * s c) *ᵥ φ) x =
      2 * ∑ c, sg B signs c * ricci signs r a c * (s c *ᵥ φ) x := by
  let F : Fin 4 → Fin 4 → Fin 4 → B := fun b k c => sg B signs b * sg B signs k * sg B signs c * r b a k c
  let M : Fin 4 → Fin 4 → Fin 4 → B := fun b k c => ((s b * t k * s c) *ᵥ φ) x
  let N : Fin 4 → B := fun k => (s k *ᵥ φ) x
  have one : ∀ (c : B) (A : Matrix (Fin 2) (Fin 2) B), ((c • A) *ᵥ φ) x = c * (A *ᵥ φ) x := fun c A => by
    rw [Matrix.smul_mulVec]; rfl
  have h1 : ∀ b k c, M c b k = M b k c + 2 * g B c b * N k - 2 * g B c k * N b := fun b k c => by
    have e : s c * t b * s k = s b * t k * s c + (2 * g B c b) • s k - (2 * g B c k) • s b := by
      have e1 : s c * t b * s k = (2 * g B c b) • s k - s b * t c * s k := by
        rw [eq_sub_of_add_eq (h.st c b), Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      have e2 : s b * t c * s k = (2 * g B c k) • s b - s b * t k * s c := by
        rw [Matrix.mul_assoc, eq_sub_of_add_eq (h.ts c k), Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      rw [e1, e2]; abel
    simp only [M, N, e, Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply, one]
  have h2 : ∀ b k c, M k c b = M b k c + 2 * g B c b * N k - 2 * g B k b * N c := fun b k c => by
    have e : s k * t c * s b = s b * t k * s c + (2 * g B c b) • s k - (2 * g B k b) • s c := by
      have e1 : s k * t c * s b = (2 * g B c b) • s k - s k * t b * s c := by
        rw [Matrix.mul_assoc, eq_sub_of_add_eq (h.ts c b), Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      have e2 : s k * t b * s c = (2 * g B k b) • s c - s b * t k * s c := by
        rw [eq_sub_of_add_eq (h.st k b), Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [e1, e2]; abel
    simp only [M, N, e, Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply, one]
  have cyc : ∀ b k c, F b k c + F k c b + F c b k = 0 := fun b k c => by
    simp only [F]
    linear_combination sg B signs b * sg B signs k * sg B signs c * (C.around k c b a + C.pairs b a k c + C.pairs k a c b + C.pairs c a b k)
  have turn1 : ∑ b, ∑ k, ∑ c, F k c b * M b k c =
      ∑ b, ∑ k, ∑ c, F b k c * (M b k c + 2 * g B c b * N k - 2 * g B c k * N b) := by
    calc _ = ∑ b, ∑ k, ∑ c, F b k c * M c b k := by
          rw [sum_comm]; exact sum_congr rfl fun k _ => sum_comm
      _ = _ := sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun c _ => by rw [h1 b k c]
  have turn2 : ∑ b, ∑ k, ∑ c, F c b k * M b k c =
      ∑ b, ∑ k, ∑ c, F b k c * (M b k c + 2 * g B c b * N k - 2 * g B k b * N c) := by
    calc _ = ∑ b, ∑ c, ∑ k, F c b k * M b k c := sum_congr rfl fun b _ => sum_comm
      _ = ∑ b, ∑ k, ∑ c, F b k c * M k c b := sum_comm
      _ = _ := sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun c _ => by rw [h2 b k c]
  have zero : ∑ b, ∑ k, ∑ c, F b k c * M b k c + ∑ b, ∑ k, ∑ c, F k c b * M b k c + ∑ b, ∑ k, ∑ c, F c b k * M b k c = 0 := by
    simp only [← sum_add_distrib, ← add_mul, cyc, zero_mul, sum_const_zero]
  rw [turn1, turn2] at zero
  have c1 : ∑ b, ∑ k, ∑ c, F b k c * (g B c b * N k) = -∑ c, sg B signs c * ricci signs r a c * N c := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : ∀ b, ∑ c, F b k c * (g B c b * N k) = -(sg B signs k * N k * (sg B signs b * r b a b k)) := fun b => by
      have := pick (fun c => sg B signs b * sg B signs k * r b a k c * N k) b
      rw [C.last b a b k]
      calc _ = ∑ c, sg B signs c * (sg B signs b * sg B signs k * r b a k c * N k) * g B c b :=
            sum_congr rfl fun c _ => by simp only [F]; ring
        _ = _ := by rw [this]; ring
    simp only [this, sum_neg_distrib, ← mul_sum]
    unfold ricci; ring
  have c2 : ∑ b, ∑ k, ∑ c, F b k c * (g B k b * N c) = ∑ c, sg B signs c * ricci signs r a c * N c := by
    calc _ = ∑ b, ∑ c, ∑ k, F b k c * (g B k b * N c) := sum_congr rfl fun b _ => sum_comm
      _ = ∑ c, ∑ b, ∑ k, F b k c * (g B k b * N c) := sum_comm
      _ = _ := by
        refine sum_congr rfl fun c _ => ?_
        have : ∀ b, ∑ k, F b k c * (g B k b * N c) = sg B signs c * N c * (sg B signs b * r b a b c) := fun b => by
          have := pick (fun k => sg B signs b * sg B signs c * r b a k c * N c) b
          calc _ = ∑ k, sg B signs k * (sg B signs b * sg B signs c * r b a k c * N c) * g B k b :=
                sum_congr rfl fun k _ => by simp only [F]; ring
            _ = _ := by rw [this]; ring
        simp only [this, ← mul_sum]
        unfold ricci; ring
  have c3 : ∑ b, ∑ k, ∑ c, F b k c * (g B c k * N b) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun k _ => ?_
    have := pick (fun c => sg B signs b * sg B signs k * r b a k c * N b) k
    have z : r b a k k = 0 := Source.half_cancel (by linear_combination C.last b a k k)
    calc _ = ∑ c, sg B signs c * (sg B signs b * sg B signs k * r b a k c * N b) * g B c k :=
          sum_congr rfl fun c _ => by simp only [F]; ring
      _ = _ := by rw [this, z]; ring
  have ex : ∑ b, ∑ k, ∑ c, F b k c * M b k c + ∑ b, ∑ k, ∑ c, F b k c * (M b k c + 2 * g B c b * N k - 2 * g B c k * N b) +
      ∑ b, ∑ k, ∑ c, F b k c * (M b k c + 2 * g B c b * N k - 2 * g B k b * N c) =
      3 * ∑ b, ∑ k, ∑ c, F b k c * M b k c + 4 * ∑ b, ∑ k, ∑ c, F b k c * (g B c b * N k) -
        2 * ∑ b, ∑ k, ∑ c, F b k c * (g B c k * N b) - 2 * ∑ b, ∑ k, ∑ c, F b k c * (g B k b * N c) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun c _ => by ring
  rw [ex, c1, c2, c3] at zero
  have third : (3 : B) * algebraMap ℂ B 3⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℂ B), ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  show ∑ b, ∑ k, ∑ c, F b k c * M b k c = 2 * ∑ c, sg B signs c * ricci signs r a c * N c
  linear_combination algebraMap ℂ B 3⁻¹ * zero - (∑ b, ∑ k, ∑ c, F b k c * M b k c - 2 * ∑ c, sg B signs c * ricci signs r a c * N c) * third

/-- What the commutator of two interacting constraints does to a part. -/
theorem bent (C : Curved signs p l r) (h : Half l s t φ) (b a : Fin 4) (x : Fin 2) : com (p b) (p a) (φ x) =
    -(algebraMap ℂ B 4⁻¹ * ∑ k, ∑ c, sg B signs k * sg B signs c * r b a k c * ((t k * s c) *ᵥ φ) x) := by
  rw [C.bend, mix_apply]
  have e : ∀ k c, sg B signs k * sg B signs c * r b a k c * l k c (φ x) =
      -(algebraMap ℂ B 4⁻¹ * (sg B signs k * sg B signs c * r b a k c * ((t k * s c) *ᵥ φ) x)) -
        algebraMap ℂ B 4⁻¹ * (sg B signs c * sg B signs k * r b a c k * ((t c * s k) *ᵥ φ) x) := fun k c => by
    rw [h.spins, Matrix.sub_mulVec, Pi.sub_apply, C.last b a k c]; ring
  simp only [e, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  rw [sum_comm (f := fun k c => sg B signs c * sg B signs k * r b a c k * ((t c * s k) *ᵥ φ) x)]
  have half := two (K := ℂ) (B := B)
  linear_combination -(algebraMap ℂ B 4⁻¹ * ∑ k, ∑ c, sg B signs k * sg B signs c * r b a k c * ((t k * s c) *ᵥ φ) x) * half

/-- **The curvature meets a part only through Ricci's numbers.** -/
theorem meets (C : Curved signs p l r) (h : Half l s t φ) (a : Fin 4) (x : Fin 2) :
    ∑ b, sg B signs b * (s b *ᵥ fun y => com (p b) (p a) (φ y)) x =
      -(algebraMap ℂ B 2⁻¹ * ∑ c, sg B signs c * ricci signs r a c * (s c *ᵥ φ) x) := by
  have e : ∀ b, sg B signs b * (s b *ᵥ fun y => com (p b) (p a) (φ y)) x =
      -(algebraMap ℂ B 4⁻¹ * ∑ k, ∑ c, sg B signs b * sg B signs k * sg B signs c * r b a k c * ((s b * t k * s c) *ᵥ φ) x) := fun b => by
    have v : (fun y => com (p b) (p a) (φ y)) = -(algebraMap ℂ B 4⁻¹ • ∑ k, ∑ c, (sg B signs k * sg B signs c * r b a k c) • ((t k * s c) *ᵥ φ)) := by
      funext y
      rw [bent C h]
      simp only [Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [v, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, mul_sum]
    rw [mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring
  simp only [e, sum_neg_distrib, ← mul_sum]
  rw [three C h]
  have q : (algebraMap ℂ B 4⁻¹) * 2 = algebraMap ℂ B 2⁻¹ := by
    rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul]; norm_num
  linear_combination -(∑ c, sg B signs c * ricci signs r a c * (s c *ᵥ φ) x) * q

/-- All second changes together. -/
def all (p : Fin 4 → Derivation ℂ B B) (φ : Fin 2 → B) (x : Fin 2) : B := ∑ a, sg B signs a * p a (p a (φ x))

/-- A symmetric sum over the two orders of the matrices. -/
theorem even (h : Half l s t φ) (v : Fin 4 → Fin 4 → Fin 2 → B) (sym : ∀ a b, v a b = v b a) (x : Fin 2) :
    ∑ a, ∑ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ v a b) x = ∑ a, sg B signs a * v a a x := by
  let A : B := ∑ a, ∑ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ v a b) x
  have swap : A = ∑ a, ∑ b, sg B signs a * sg B signs b * ((t b * s a) *ᵥ v a b) x := by
    show ∑ a, ∑ b, _ = _
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sym b a]; ring
  have twice : A + A = 2 * ∑ a, sg B signs a * v a a x := by
    have e : A + A = ∑ a, ∑ b, (sg B signs a * sg B signs b * ((t a * s b) *ᵥ v a b) x +
        sg B signs a * sg B signs b * ((t b * s a) *ᵥ v a b) x) := by
      simp only [sum_add_distrib]; rw [← swap]
    rw [e, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have one : ∀ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ v a b) x + sg B signs a * sg B signs b * ((t b * s a) *ᵥ v a b) x =
        sg B signs b * (2 * sg B signs a * v a b x) * g B b a := fun b => by
      rw [← mul_add, ← Pi.add_apply, ← Matrix.add_mulVec, h.ts, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, g_symm a b]
      ring
    simp only [one]
    rw [pick]; ring
  have := Source.half_cancel (b := A - ∑ a, sg B signs a * v a a x) (by linear_combination twice)
  exact sub_eq_zero.mp this

/-- **Each part alone.** If the parts obey the one constraint, each part obeys
    by itself an equation of second order. The curvature enters through its
    total only. -/
theorem second (C : Curved signs p l r) (h : Half l s t φ) (fix : ∀ a b x y, p a (s b x y) = 0) {μ ν : B} (fix' : ∀ a, p a μ = 0)
    (h1 : ∀ x, ∑ b, sg B signs b * (s b *ᵥ fun y => p b (φ y)) x = μ * χ x)
    (h2 : ∀ x, ∑ b, sg B signs b * (t b *ᵥ fun y => p b (χ y)) x = ν * φ x) (x : Fin 2) :
    all p φ x = (μ * ν - algebraMap ℂ B 4⁻¹ * total signs r) * φ x := by
  let dd : Fin 4 → Fin 4 → Fin 2 → B := fun a b y => p a (p b (φ y))
  let Q : B := ∑ a, ∑ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ dd a b) x
  let W : B := ∑ a, ∑ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ dd b a) x
  -- a sum inside and outside of a matrix
  have pull : ∀ (a : Fin 4) (v : Fin 4 → Fin 2 → B), sg B signs a * (t a *ᵥ fun y => ∑ b, sg B signs b * (s b *ᵥ v b) y) x =
      ∑ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ v b) x := fun a v => by
    have e : (fun y => ∑ b, sg B signs b * (s b *ᵥ v b) y) = ∑ b, sg B signs b • (s b *ᵥ v b) := by
      funext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have hQ : Q = μ * ν * φ x := by
    have d1 : ∀ a y, ∑ b, sg B signs b * (s b *ᵥ dd a b) y = μ * p a (χ y) := fun a y => by
      have := congrArg (p a) (h1 y)
      rw [Derivation.leibniz, fix', smul_zero, add_zero, smul_eq_mul, map_sum] at this
      rw [← this]
      refine sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, Curve.still, smul_zero, add_zero, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, fix, mul_zero, add_zero, smul_eq_mul, dd]
    have : Q = ∑ a, sg B signs a * (t a *ᵥ fun y => μ * p a (χ y)) x := by
      refine sum_congr rfl fun a _ => ?_
      rw [← pull a (dd a)]; simp only [d1]
    rw [this, mul_assoc, ← h2, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW : W - Q = -(algebraMap ℂ B 2⁻¹ * total signs r * φ x) := by
    have e : W - Q = ∑ a, sg B signs a * (t a *ᵥ fun y => ∑ b, sg B signs b * (s b *ᵥ fun z => com (p b) (p a) (φ z)) y) x := by
      show ∑ a, _ - ∑ a, _ = _
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [pull a (fun b z => com (p b) (p a) (φ z)), ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, com_apply, dd]; ring
    rw [e]
    simp only [meets C h]
    have e2 : ∀ a, sg B signs a * (t a *ᵥ fun y => -(algebraMap ℂ B 2⁻¹ * ∑ c, sg B signs c * ricci signs r a c * (s c *ᵥ φ) y)) x =
        -(algebraMap ℂ B 2⁻¹ * ∑ c, sg B signs a * sg B signs c * ((t a * s c) *ᵥ fun y => ricci signs r a c * φ y) x) := fun a => by
      rw [← pull a (fun c y => ricci signs r a c * φ y)]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]; ring
    simp only [e2, sum_neg_distrib, ← mul_sum]
    rw [even h (fun a c y => ricci signs r a c * φ y) (fun a c => funext fun y => by
      show ricci signs r a c * _ = ricci signs r c a * _
      rw [C.ricci_symm a c])]
    unfold total
    simp only [mul_assoc, sum_mul]
  have hS : Q + W = 2 * all p φ x := by
    have e : Q + W = ∑ a, ∑ b, sg B signs a * sg B signs b * ((t a * s b) *ᵥ (dd a b + dd b a)) x := by
      show ∑ a, _ + ∑ a, _ = _
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b _ => by rw [Matrix.mulVec_add, Pi.add_apply]; ring
    rw [e, even h (fun a b => dd a b + dd b a) (fun a b => add_comm _ _)]
    unfold all
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by simp only [Pi.add_apply, dd]; ring
  have q : (algebraMap ℂ B 4⁻¹) * 2 = algebraMap ℂ B 2⁻¹ := by
    rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul]; norm_num
  have := Source.half_cancel (b := all p φ x - (μ * ν - algebraMap ℂ B 4⁻¹ * total signs r) * φ x) (by
    linear_combination -hS + 2 * hQ + hW + total signs r * φ x * q)
  exact sub_eq_zero.mp this

#print axioms three
#print axioms bent
#print axioms meets
#print axioms second
end Pull
