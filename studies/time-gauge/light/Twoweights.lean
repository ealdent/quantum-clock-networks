import Geomcount

/- **Two lists of energies that belong to each other.** The first list has the energies `E i`, the second one the energies `L j`. The number `q i j` is the chance to find `j` in `i`, and also the chance to find `i` in `j`. The mean of the `L j` in `i` is exactly `E i`. The mean of the `E i` in `j` is not much larger than `L j`: it is at most `(L j + D) / a` with a number `a` near one. Nothing else is asked, and there is no bound for the difference of the two energies. Each member gets the weight `exp (- β * energy)`. **If a finite set `G` of the first list has more than a certain part of the weight, there is one `j` with an energy of at most `Λ` that is in `G` with a chance of more than `ρ`** (`heavy`). The other theorems count the weight of the patterns of quanta, if `β` is changed. -/
namespace Twoweights
open Waveclocks (energy)
open Geomcount

/-- The mean of `exp (- c * E)` is at least `exp (- c * (mean of E))`. -/
theorem mean_exp {I : Type*} {p E : I → ℝ} {m : ℝ} (c : ℝ) (p0 : ∀ i, 0 ≤ p i) (one : HasSum p 1) (mean : HasSum (fun i => E i * p i) m) (sum : Summable fun i => Real.exp (-c * E i) * p i) : Real.exp (-c * m) ≤ ∑' i, Real.exp (-c * E i) * p i := by
  have h := ((one.mul_left (1 + c * m)).sub (mean.mul_left c)).mul_left (Real.exp (-c * m))
  rw [show Real.exp (-c * m) * ((1 + c * m) * 1 - c * m) = Real.exp (-c * m) by ring] at h
  refine hasSum_le (fun i => ?_) h sum.hasSum
  have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c * (E i - m))) (Real.exp_pos (-c * m)).le
  rw [← Real.exp_add, show -c * m + -c * (E i - m) = -c * E i by ring] at k
  calc _ = Real.exp (-c * m) * (-c * (E i - m) + 1) * p i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k (p0 i)

variable {B J : Type*} {q : B → J → ℝ} {E : B → ℝ} {L m : J → ℝ} {a D : ℝ}

/-- The whole weight of the second list is not much more than the weight of the first list for the number `a * β` instead of `β`. -/
theorem after (q0 : ∀ i j, 0 ≤ q i j) (rows : ∀ i, HasSum (q i) 1) (cols : ∀ j, HasSum (fun i => q i j) 1) (back : ∀ j, HasSum (fun i => E i * q i j) (m j)) (low : ∀ j, a * m j ≤ L j + D) {β Z : ℝ} (β0 : 0 ≤ β) (hZ : ∀ t : Finset B, ∑ i ∈ t, Real.exp (-(β * a) * E i) ≤ Z) (t : Finset J) : ∑ j ∈ t, Real.exp (-β * L j) ≤ Real.exp (β * D) * Z := by
  have sE : Summable fun i => Real.exp (-(β * a) * E i) := summable_of_sum_le (fun i => (Real.exp_pos _).le) hZ
  have q1 : ∀ i j, q i j ≤ 1 := fun i j => le_hasSum (rows i) j fun k _ => q0 i k
  have sq : ∀ j, Summable fun i => Real.exp (-(β * a) * E i) * q i j := fun j => sE.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le (q0 i j)) fun i => mul_le_of_le_one_right (Real.exp_pos _).le (q1 i j)
  have each : ∀ j, Real.exp (-β * L j) ≤ Real.exp (β * D) * ∑' i, Real.exp (-(β * a) * E i) * q i j := fun j => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_exp (β * a) (fun i => q0 i j) (cols j) (back j) (sq j)) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (low j) β0])
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun j _ => sq j]
  refine mul_le_mul_of_nonneg_left (le_trans (Summable.tsum_le_tsum (fun i => ?_) (summable_sum fun j _ => sq j) sE) (sE.tsum_le_of_sum_le hZ)) (Real.exp_pos _).le
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (sum_le_hasSum t (fun j _ => q0 i j) (rows i))

/-- **One member of the second list has the property `G`, and its energy is not large.** The numbers are those of the comment at the top. `Z` and `Z'` are bounds for the weight of the first list with `a * β` and with `a * β / 2`. -/
theorem heavy (q0 : ∀ i j, 0 ≤ q i j) (rows : ∀ i, HasSum (q i) 1) (cols : ∀ j, HasSum (fun i => q i j) 1) (into : ∀ i, HasSum (fun j => L j * q i j) (E i)) (back : ∀ j, HasSum (fun i => E i * q i j) (m j)) (low : ∀ j, a * m j ≤ L j + D) {β Z Z' ρ Λ : ℝ} (β0 : 0 ≤ β) (hZ : ∀ t : Finset B, ∑ i ∈ t, Real.exp (-(β * a) * E i) ≤ Z) (hZ' : ∀ t : Finset B, ∑ i ∈ t, Real.exp (-(β / 2 * a) * E i) ≤ Z')
    (G : Finset B) (ρ0 : 0 ≤ ρ) (much : ρ * (Real.exp (β * D) * Z) + Real.exp (-(β / 2 * Λ)) * (Real.exp (β / 2 * D) * Z') < ∑ i ∈ G, Real.exp (-β * E i)) : ∃ j, ρ < ∑ i ∈ G, q i j ∧ L j ≤ Λ := by
  by_contra no
  push_neg at no
  have q1 : ∀ i j, q i j ≤ 1 := fun i j => le_hasSum (rows i) j fun k _ => q0 i k
  have w1 := after q0 rows cols back low β0 hZ
  have w2 := after q0 rows cols back low (by positivity : 0 ≤ β / 2) hZ'
  have s1 : Summable fun j => Real.exp (-β * L j) := summable_of_sum_le (fun j => (Real.exp_pos _).le) w1
  have s2 : Summable fun j => Real.exp (-(β / 2) * L j) := summable_of_sum_le (fun j => (Real.exp_pos _).le) w2
  have sq : ∀ i, Summable fun j => Real.exp (-β * L j) * q i j := fun i => s1.of_nonneg_of_le (fun j => mul_nonneg (Real.exp_pos _).le (q0 i j)) fun j => mul_le_of_le_one_right (Real.exp_pos _).le (q1 i j)
  have few : ∀ j, ∑ i ∈ G, q i j ≤ ρ + Real.exp (β / 2 * (L j - Λ)) := fun j => by
    by_cases h : ρ < ∑ i ∈ G, q i j
    · have k : 0 ≤ β / 2 * (L j - Λ) := mul_nonneg (by positivity) (sub_nonneg.mpr (no j h).le)
      have := Real.one_le_exp k
      have := sum_le_hasSum G (fun i _ => q0 i j) (cols j)
      linarith
    · have := Real.exp_pos (β / 2 * (L j - Λ))
      linarith
  have le : ∑ i ∈ G, Real.exp (-β * E i) ≤ ∑' j, (ρ * Real.exp (-β * L j) + Real.exp (-(β / 2 * Λ)) * Real.exp (-(β / 2) * L j)) := by
    refine (Finset.sum_le_sum fun i _ => mean_exp β (q0 i) (rows i) (into i) (sq i)).trans ?_
    rw [← Summable.tsum_finsetSum fun i _ => sq i]
    refine Summable.tsum_le_tsum (fun j => ?_) (summable_sum fun i _ => sq i) ((s1.mul_left ρ).add (s2.mul_left _))
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (few j) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, mul_comm ρ]
    congr 2
    ring
  rw [(s1.mul_left ρ).tsum_add (s2.mul_left _), tsum_mul_left, tsum_mul_left] at le
  have k1 := mul_le_mul_of_nonneg_left (s1.tsum_le_of_sum_le w1) ρ0
  have k2 := mul_le_mul_of_nonneg_left (s2.tsum_le_of_sum_le w2) (Real.exp_pos (-(β / 2 * Λ))).le
  linarith

/-- The part of the weight above zero falls at most in step with the number `a`. -/
theorem bend {a x : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : a * (1 - Real.exp (-x)) ≤ 1 - Real.exp (-(a * x)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (0 : ℝ)) a0 (sub_nonneg.mpr a1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, mul_neg] at h
  linarith

variable {κ : Type*} [Fintype κ] {f : κ → ℝ}

/-- **The whole weight of the patterns** for `β * a` is at most `(1 / a) ^ d` times that for `β`. Here `d` is the number of the waves. -/
theorem whole_bend {β a : ℝ} (β0 : 0 < β) (a0 : 0 < a) (a1 : a ≤ 1) (pos : ∀ k, 0 < f k) : whole f (β * a) ≤ (a ^ Fintype.card κ)⁻¹ * whole f β := by
  rw [whole, whole, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have lt : ∀ c, 0 < c → ∀ k, 0 < 1 - Real.exp (-c * f k) := fun c c0 k => sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos c0 (pos k); linarith))
  refine Finset.prod_le_prod (fun k _ => (inv_pos.mpr (lt _ (mul_pos β0 a0) k)).le) fun k _ => ?_
  rw [← mul_inv]
  refine inv_anti₀ (mul_pos a0 (lt β β0 k)) ?_
  have := bend (x := β * f k) a0.le a1
  rwa [show -(a * (β * f k)) = -(β * a) * f k by ring, ← neg_mul] at this

#print axioms mean_exp
#print axioms after
#print axioms heavy
#print axioms bend
#print axioms whole_bend
end Twoweights
