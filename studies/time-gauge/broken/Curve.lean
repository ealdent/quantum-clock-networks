import Bend

/- What the laws of commutators say about the numbers by which two
   interacting constraints fail to have the commutators of the symmetric
   pattern. They are the numbers of a curved spacetime. -/
namespace Curve
open Finset Table Bend

variable {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Fintype ι] [DecidableEq ι]

/-- The interacting constraints are chosen so that their commutators are
    idle, which is always possible (`Bend.Readings.settle`). The numbers r
    say which idle constraint it is. They may depend on the reading. -/
structure Curved (η : ι → K) (p : ι → Derivation K B B) (l : ι → ι → Derivation K B B) (r : ι → ι → ι → ι → B) :
    Prop where
  clocks : Readings η p l
  last : ∀ i j k m, r i j k m = - r i j m k
  bend : ∀ i j, com (p i) (p j) = mix l fun k m => sg B η k * sg B η m * r i j k m

variable {η : ι → K} {p : ι → Derivation K B B} {l : ι → ι → Derivation K B B} {r : ι → ι → ι → ι → B}

theorem Curved.up (C : Curved η p l r) (i j k m : ι) :
    sg B η k * sg B η m * r i j k m = - (sg B η m * sg B η k * r i j m k) := by
  rw [C.last i j k m]; ring

theorem Curved.down (C : Curved η p l r) {k m : ι} {x : B} (h : sg B η k * sg B η m * x = 0) : x = 0 := by
  linear_combination (sg B η k * sg B η m) * h - (sg B η m * sg B η m * x) * C.clocks.sg_sq k - x * C.clocks.sg_sq m

/-- Idle constraints with equal effect have equal amounts. -/
theorem Curved.zero (C : Curved η p l r) {w : ι → ι → B} (hw : ∀ k m, w k m = - w m k) (h : mix l w = 0) (k m : ι) :
    w k m = 0 :=
  (C.clocks.free 0 w hw (by simp [h])).2 k m

theorem Curved.first_two (C : Curved η p l r) (i j k m : ι) : r i j k m = - r j i k m := by
  have h := C.zero (w := fun k m => sg B η k * sg B η m * (r i j k m + r j i k m))
    (fun k m => by linear_combination C.up i j k m + C.up j i k m) (by
      have e : (fun k m => sg B η k * sg B η m * (r i j k m + r j i k m)) =
          (fun k m => sg B η k * sg B η m * r i j k m) + fun k m => sg B η k * sg B η m * r j i k m := by
        funext k m; simp only [Pi.add_apply]; ring
      rw [e, mix_add, ← C.bend, ← C.bend, com_swap, neg_add_cancel]) k m
  exact eq_neg_of_add_eq_zero_left (C.down h)

variable [CharZero K]

/-- The commutator of three interacting constraints. -/
theorem Curved.triple (C : Curved η p l r) (i j k : ι) : com (p i) (com (p j) (p k)) =
    mix l (fun a c => p i (sg B η a * sg B η c * r j k a c)) - ∑ a, (sg B η a * r j k a i) • p a := by
  rw [C.bend, com_swap, C.clocks.mix_turn (C.up j k), neg_sub]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  linear_combination (sg B η a * r j k a i) * C.clocks.sg_sq i

theorem Curved.jacobi (C : Curved η p l r) (i j k : ι) :
    (∀ a, r j k a i + r k i a j + r i j a k = 0) ∧
      ∀ a c, p i (r j k a c) + p j (r k i a c) + p k (r i j a c) = 0 := by
  have J := com_jacobi (p i) (p j) (p k)
  have J : com (p i) (com (p j) (p k)) + com (p j) (com (p k) (p i)) + com (p k) (com (p i) (p j)) = 0 := by
    rw [J, com_swap (com (p i) (p j)) (p k), com_swap (p i) (p k)]
    refine Derivation.ext fun x => ?_
    simp only [com_apply, Derivation.add_apply, Derivation.neg_apply, map_neg, Derivation.zero_apply]; ring
  rw [C.triple, C.triple, C.triple] at J
  have still : ∀ (D : Derivation K B B) i, D (sg B η i) = 0 := fun D i => D.map_algebraMap _
  have pull : ∀ i j k a c, p i (sg B η a * sg B η c * r j k a c) = sg B η a * sg B η c * p i (r j k a c) :=
    fun i j k a c => by
      simp only [Derivation.leibniz, still, smul_eq_mul]; ring
  simp only [pull] at J
  have h := C.clocks.free (fun a => - (sg B η a * r j k a i) + - (sg B η a * r k i a j) + - (sg B η a * r i j a k))
    ((fun a c => sg B η a * sg B η c * p i (r j k a c)) + (fun a c => sg B η a * sg B η c * p j (r k i a c)) +
      fun a c => sg B η a * sg B η c * p k (r i j a c)) (fun a c => by
        simp only [Pi.add_apply]
        rw [C.last j k a c, C.last k i a c, C.last i j a c, map_neg, map_neg, map_neg]; ring) (by
      rw [mix_add, mix_add]
      simp only [add_smul, sum_add_distrib, neg_smul, sum_neg_distrib]
      rw [← J]; abel)
  refine ⟨fun a => ?_, fun a c => ?_⟩
  · have := h.1 a
    refine C.down (k := a) (m := a) ?_
    linear_combination (- sg B η a) * this
  · have := h.2 a c
    simp only [Pi.add_apply] at this
    exact C.down (k := a) (m := c) (by linear_combination this)

/-- **First identity.** -/
theorem Curved.around (C : Curved η p l r) (i j k m : ι) : r i j k m + r j k i m + r k i j m = 0 := by
  have h := (C.jacobi i j k).1 m
  rw [C.last i j k m, C.last j k i m, C.last k i j m]
  linear_combination -h

/-- **Second identity.** -/
theorem Curved.change (C : Curved η p l r) (i j k a c : ι) :
    p i (r j k a c) + p j (r k i a c) + p k (r i j a c) = 0 := (C.jacobi i j k).2 a c

/-- The two pairs can be exchanged. -/
theorem Curved.pairs (C : Curved η p l r) (i j k m : ι) : r i j k m = r k m i j := by
  have h : 2 * (r i j k m - r k m i j) = 0 := by
    linear_combination C.last i j k m + C.last i k j m - C.first_two i k j m - C.last i m j k + C.first_two i m j k + C.first_two i m k j - C.last j k i m + C.last j m i k - C.first_two j m k i - C.last k m i j + C.around i j k m + C.around j k m i - C.around k m i j - C.around m i j k
  exact sub_eq_zero.mp (twice K h)


/-! ## The part of the curvature that acts on volumes -/

omit [Fintype ι] [CharZero K] [DecidableEq ι] in
theorem still (D : Derivation K B B) (i : ι) : D (sg B η i) = 0 := D.map_algebraMap _

omit [CharZero K] [DecidableEq ι] in
theorem through (D : Derivation K B B) (f : ι → B) : D (∑ i, sg B η i * f i) = ∑ i, sg B η i * D (f i) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [Derivation.leibniz, still, smul_zero, add_zero, smul_eq_mul]

/-- Ricci's numbers. -/
def ricci (η : ι → K) (r : ι → ι → ι → ι → B) (j m : ι) : B := ∑ i, sg B η i * r i j i m
/-- Their sum. -/
def total (η : ι → K) (r : ι → ι → ι → ι → B) : B := ∑ j, sg B η j * ricci η r j j
/-- Einstein's numbers. -/
def einstein (η : ι → K) (r : ι → ι → ι → ι → B) (j m : ι) : B :=
  ricci η r j m - algebraMap K B 2⁻¹ * total η r * algebraMap K B (d η j m)

theorem Curved.ricci_symm (C : Curved η p l r) (j m : ι) : ricci η r j m = ricci η r m j :=
  sum_congr rfl fun i _ => by rw [C.pairs i j i m]

/-- What changes in all directions together adds up. -/
theorem Curved.contract (C : Curved η p l r) (a : ι) :
    2 * ∑ b, sg B η b * p b (ricci η r a b) = p a (total η r) := by
  -- the second identity, summed over one pair
  have one : ∀ c m, p a (ricci η r c m) + ∑ b, sg B η b * p b (r c a b m) - p c (ricci η r a m) = 0 := fun c m => by
    have h : ∀ b, sg B η b * p a (r b c b m) + sg B η b * p b (r c a b m) - sg B η b * p c (r b a b m) = 0 :=
      fun b => by
        have := C.change a b c b m
        rw [show r a b b m = - r b a b m from C.first_two a b b m, map_neg] at this
        linear_combination sg B η b * this
    unfold ricci
    rw [through, through, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_eq_zero fun b _ => h b
  have two : ∀ c, sg B η c * p a (ricci η r c c) + sg B η c * ∑ b, sg B η b * p b (r c a b c) -
      sg B η c * p c (ricci η r a c) = 0 := fun c => by linear_combination sg B η c * one c c
  have s := sum_eq_zero fun c (_ : c ∈ univ) => two c
  rw [sum_sub_distrib, sum_add_distrib] at s
  have e : ∑ c, sg B η c * ∑ b, sg B η b * p b (r c a b c) = - ∑ b, sg B η b * p b (ricci η r a b) := by
    simp only [mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold ricci
    rw [through, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [C.last c a b c, map_neg]; ring
  rw [e] at s
  unfold total
  rw [through]
  linear_combination -s

/-- **Einstein's numbers are conserved.** -/
theorem Curved.conserved (C : Curved η p l r) (a : ι) : ∑ b, sg B η b * p b (einstein η r a b) = 0 := by
  have h : ∀ b, sg B η b * p b (einstein η r a b) = sg B η b * p b (ricci η r a b) -
      algebraMap K B 2⁻¹ * (sg B η b * algebraMap K B (d η a b) * p b (total η r)) := fun b => by
    unfold einstein
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul]; ring
  simp only [h, sum_sub_distrib, ← mul_sum]
  have e : ∑ b, sg B η b * algebraMap K B (d η a b) * p b (total η r) = p a (total η r) := by
    rw [sum_eq_single a (fun b _ h => by rw [d_ne (Ne.symm h), map_zero]; ring) (by simp), d_self]
    show sg B η a * sg B η a * _ = _
    rw [C.clocks.sg_sq, one_mul]
  rw [e]
  linear_combination algebraMap K B 2⁻¹ * C.contract a - (∑ b, sg B η b * p b (ricci η r a b)) * two (K := K) (B := B)

/-! ## The symmetry cannot be broken evenly -/

omit [CharZero K] in
theorem lie_mul (D E : Derivation K B B) (f : B) : com D (f • E) = f • com D E + D f • E := by
  refine Derivation.ext fun x => ?_
  simp only [com_apply, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]; ring

/-- One idle constraint for two different directions. -/
theorem _root_.Bend.Readings.lone (R : Readings η p l) {i j : ι} (h : i ≠ j) {f : ι → B} {g : B}
    (e : ∑ k, f k • p k + g • l i j = 0) : g = 0 := by
  have := (R.free f (fun k m => g * ((if k = i ∧ m = j then 1 else 0) - if k = j ∧ m = i then 1 else 0))
    (fun k m => by simp only [and_comm (a := m = i), and_comm (a := m = j)]; ring) (by
      rw [← e]
      congr 1
      refine Derivation.ext fun x => ?_
      rw [mix_apply, Derivation.smul_apply, smul_eq_mul]
      have s1 : ∑ k, ∑ m, g * (if k = i ∧ m = j then 1 else 0) * l k m x = g * l i j x := by
        rw [sum_eq_single i (fun k _ h => sum_eq_zero fun m _ => by rw [if_neg (fun e => h e.1)]; ring) (by simp),
          sum_eq_single j (fun m _ h => by rw [if_neg (fun e => h e.2)]; ring) (by simp), if_pos ⟨rfl, rfl⟩, mul_one]
      have s2 : ∑ k, ∑ m, g * (if k = j ∧ m = i then 1 else 0) * l k m x = g * l j i x := by
        rw [sum_eq_single j (fun k _ h => sum_eq_zero fun m _ => by rw [if_neg (fun e => h e.1)]; ring) (by simp),
          sum_eq_single i (fun m _ h => by rw [if_neg (fun e => h e.2)]; ring) (by simp), if_pos ⟨rfl, rfl⟩, mul_one]
      simp only [mul_sub, sub_mul, sum_sub_distrib]
      rw [s1, s2, R.anti j i, Derivation.neg_apply]
      linear_combination g * l i j x * two (K := K) (B := B))).2 i j
  simpa [h] using this

/-- **An even change is no change.** If at every reading the commutators are
    those of a symmetric pattern, with a number f that may depend on the
    reading, then no constraint changes f. -/
theorem _root_.Bend.Readings.even (R : Readings η p l) (three : 3 ≤ Fintype.card ι) {f : B}
    (h : ∀ i j, com (p i) (p j) = f • l i j) : (∀ i, p i f = 0) ∧ ∀ i j, l i j f = 0 := by
  have new : ∀ s : Finset ι, s.card ≤ 2 → ∃ k, k ∉ s := fun s hs => fresh s (by omega)
  let g : ι → ι → B := fun i j => algebraMap K B (d η i j)
  have g0 : ∀ {i j}, i ≠ j → g i j = 0 := fun h => by simp only [g]; rw [show d η _ _ = 0 from d_ne h, map_zero]
  have g1 : ∀ i, g i i = sg B η i := fun i => by simp only [g]; rw [show d η i i = η i from d_self i]; rfl
  constructor
  · have C : Curved η p l fun i j k m => f * (g i k * g j m - g i m * g j k) := by
      refine ⟨R, fun i j k m => by ring, fun i j => ?_⟩
      rw [h]
      refine Derivation.ext fun x => ?_
      rw [mix_apply, Derivation.smul_apply, smul_eq_mul]
      have s : ∀ i j, ∑ k, ∑ m, sg B η k * sg B η m * (f * (g i k * g j m)) * l k m x = f * l i j x := fun i j => by
        rw [sum_eq_single i (fun k _ h => sum_eq_zero fun m _ => by rw [g0 (Ne.symm h)]; ring) (by simp),
          sum_eq_single j (fun m _ h => by rw [g0 (Ne.symm h)]; ring) (by simp), g1, g1]
        linear_combination (sg B η j * sg B η j * f * l i j x) * R.sg_sq i + f * l i j x * R.sg_sq j
      have e : ∀ k m, sg B η k * sg B η m * (f * (g i k * g j m - g i m * g j k)) * l k m x =
          sg B η k * sg B η m * (f * (g i k * g j m)) * l k m x -
            sg B η k * sg B η m * (f * (g j k * g i m)) * l k m x := fun k m => by ring
      simp only [e, sum_sub_distrib]
      rw [s, s, R.anti j i, Derivation.neg_apply]
      linear_combination (- f * l i j x) * two (K := K) (B := B)
    intro i
    obtain ⟨j, hj⟩ := new {i} (by simp)
    obtain ⟨k, hk⟩ := new {i, j} card_le_two
    simp only [mem_insert, mem_singleton, not_or] at hj hk
    have := C.change i j k j k
    simp only [g0 (Ne.symm hj), g0 (Ne.symm hk.1), g0 hk.2, g0 (Ne.symm hk.2), g1, mul_zero, zero_mul,
      sub_zero, map_zero, add_zero] at this
    rw [Derivation.leibniz, Derivation.leibniz, still, still] at this
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at this
    exact C.down (k := j) (m := k) this
  · intro a b
    obtain ⟨i, hi⟩ := new ∅ (by simp)
    obtain ⟨j, hj⟩ := new {i} (by simp)
    simp only [mem_singleton] at hj
    refine R.lone (Ne.symm hj) (f := 0) ?_
    have J := com_jacobi (l a b) (p i) (p j)
    rw [h, lie_mul, R.table, R.turn, R.turn, com_sub, com_num, com_num, h, h, com_swap (p i), com_sub, com_num, com_num,
      h, h, R.anti a i, R.anti b i] at J
    refine Derivation.ext fun x => ?_
    have J := Derivation.congr_fun J x
    simp only [Derivation.add_apply, Derivation.sub_apply, Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul,
      Algebra.smul_def, Pi.zero_apply, sum_const_zero, zero_smul, Derivation.zero_apply, zero_add] at J ⊢
    linear_combination J

#print axioms Curved.jacobi
#print axioms Curved.pairs
#print axioms Curved.contract
#print axioms Curved.conserved
#print axioms Bend.Readings.even
end Curve
