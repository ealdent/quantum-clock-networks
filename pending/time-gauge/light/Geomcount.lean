import Waveclocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- **Most of the weight is where all waves have quanta.** Finitely many waves have the frequencies `f k > 0`. A pattern `n` of quanta gets the weight `exp (- energy / X)`. This weight is a product over the waves, and for each wave the sum is geometric. Let `d` be the number of the waves. The patterns in which every wave has an energy between about `X / (m d)` and `X log (m d)` have at least the share `1 - 2 / m` of the whole weight (`share`). The matter can add finitely many levels with energies `c i` of its own. -/
namespace Geomcount
open Waveclocks (energy)

section one
variable {q : ℝ}

/-- A geometric sum from `a` to `b`. -/
theorem from_to (q1 : q < 1) {a b : ℕ} (ab : a ≤ b + 1) : ∑ j ∈ Finset.Icc a b, q ^ j = (q ^ a - q ^ (b + 1)) * (1 - q)⁻¹ := by
  have e : Finset.Icc a b = Finset.Ico a (b + 1) := by ext j; simp [Nat.lt_succ_iff]
  rw [e, geom_sum_Ico q1.ne ab, ← div_eq_mul_inv, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- A product of numbers that are nearly one. -/
theorem prod_near {κ : Type*} (s : Finset κ) {x : κ → ℝ} {ε : ℝ} (e1 : ε ≤ 1) (h : ∀ k ∈ s, 1 - ε ≤ x k) : 1 - s.card * ε ≤ ∏ k ∈ s, x k := by
  have p : (1 - ε) ^ s.card ≤ ∏ k ∈ s, x k := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) h
  have b := one_add_mul_le_pow (show -2 ≤ -ε by linarith) s.card
  rw [← sub_eq_add_neg] at b
  linarith
end one

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ℝ} {ι : Type*} [Fintype ι]

/-- The patterns in which each wave `k` has at least `a k` and at most `b k` quanta. -/
noncomputable def range (a b : κ → ℕ) : Finset (κ →₀ ℕ) := (Fintype.piFinset fun k => Finset.Icc (a k) (b k)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem range_mem {a b : κ → ℕ} {n : κ →₀ ℕ} : n ∈ range a b ↔ ∀ k, a k ≤ n k ∧ n k ≤ b k := by
  rw [range, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩ k
    simpa using Fintype.mem_piFinset.mp hx k
  · exact fun h => ⟨n, Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (h k), Finsupp.ext fun k => rfl⟩

omit [DecidableEq κ] in
/-- The weight of a pattern is a product over the waves. -/
theorem weight (β : ℝ) (n : κ →₀ ℕ) : Real.exp (-β * energy f n) = ∏ k, Real.exp (-β * f k) ^ n k := by
  rw [energy, Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The sum over a range is a product of sums. -/
theorem range_sum (β : ℝ) (a b : κ → ℕ) : ∑ n ∈ range a b, Real.exp (-β * energy f n) = ∏ k, ∑ j ∈ Finset.Icc (a k) (b k), Real.exp (-β * f k) ^ j := by
  rw [Finset.prod_univ_sum, range, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ => weight β _

variable {β : ℝ}

omit [Fintype κ] [DecidableEq κ] in
/-- The weight of one quantum is between zero and one. -/
theorem factor (β0 : 0 < β) (pos : ∀ k, 0 < f k) (k : κ) : 0 < Real.exp (-β * f k) ∧ Real.exp (-β * f k) < 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by have := mul_pos β0 (pos k); linarith)⟩

/-- The whole weight of the waves. -/
noncomputable def whole (f : κ → ℝ) (β : ℝ) : ℝ := ∏ k, (1 - Real.exp (-β * f k))⁻¹

omit [DecidableEq κ] in
theorem whole_pos (β0 : 0 < β) (pos : ∀ k, 0 < f k) : 0 < whole f β := Finset.prod_pos fun k _ => inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := mul_pos β0 (pos k); linarith)))

/-- No finite set of patterns has more than the whole weight. -/
theorem at_most (β0 : 0 < β) (pos : ∀ k, 0 < f k) (t : Finset (κ →₀ ℕ)) : ∑ n ∈ t, Real.exp (-β * energy f n) ≤ whole f β := by
  have sub : t ⊆ range (fun _ => 0) fun k => ∑ n ∈ t, n k := fun n hn => range_mem.mpr fun k => ⟨Nat.zero_le _, Finset.single_le_sum (f := fun n : κ →₀ ℕ => n k) (fun _ _ => Nat.zero_le _) hn⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (Real.exp_pos _).le).trans ?_
  rw [range_sum]
  refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun j _ => by positivity) fun k _ => ?_
  obtain ⟨q0, q1⟩ := factor β0 pos k
  rw [from_to q1 (Nat.zero_le _), pow_zero]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr q1.le)) (by linarith [pow_pos q0 (∑ n ∈ t, n k + 1)])

/-- The least number of quanta: the energy of the wave is about `X / (m d)`. -/
noncomputable def least (f : κ → ℝ) (X m : ℝ) (k : κ) : ℕ := ⌊X / (m * Fintype.card κ * f k)⌋₊

/-- The largest number of quanta: the energy of the wave is about `X log (m d)`. -/
noncomputable def most (f : κ → ℝ) (X m : ℝ) (k : κ) : ℕ := ⌊X * Real.log (m * Fintype.card κ) / f k⌋₊

omit [DecidableEq κ] in
/-- One wave: only a small part of the weight is outside of the range. -/
theorem each (pos : ∀ k, 0 < f k) {X m : ℝ} (X0 : 0 < X) (m1 : 1 ≤ m) (k : κ) : 1 - 2 / (m * Fintype.card κ) ≤ Real.exp (-(1 / X) * f k) ^ least f X m k - Real.exp (-(1 / X) * f k) ^ (most f X m k + 1) := by
  have d1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨k⟩
  have md : 1 ≤ m * Fintype.card κ := one_le_mul_of_one_le_of_one_le m1 d1
  have md0 : 0 < m * Fintype.card κ := by linarith
  have fk := pos k
  have lo : 1 - 1 / (m * Fintype.card κ) ≤ Real.exp (-(1 / X) * f k) ^ least f X m k := by
    rw [← Real.exp_nat_mul]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h : (least f X m k : ℝ) ≤ X / (m * Fintype.card κ * f k) := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 / X * f k by positivity)
    rw [show X / (m * Fintype.card κ * f k) * (1 / X * f k) = 1 / (m * Fintype.card κ) by field_simp] at h2
    linarith
  have hi : Real.exp (-(1 / X) * f k) ^ (most f X m k + 1) ≤ 1 / (m * Fintype.card κ) := by
    rw [← Real.exp_nat_mul, show 1 / (m * Fintype.card κ) = Real.exp (-Real.log (m * Fintype.card κ)) by rw [Real.exp_neg, Real.exp_log md0, one_div]]
    refine Real.exp_le_exp.mpr ?_
    have h : X * Real.log (m * Fintype.card κ) / f k ≤ (most f X m k + 1 : ℕ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 / X * f k by positivity)
    rw [show X * Real.log (m * Fintype.card κ) / f k * (1 / X * f k) = Real.log (m * Fintype.card κ) by field_simp] at h2
    linarith
  have : 2 / (m * Fintype.card κ) = 1 / (m * Fintype.card κ) + 1 / (m * Fintype.card κ) := by ring
  linarith

/-- **The share of the patterns in which every wave has quanta, but not too many.** -/
theorem share (pos : ∀ k, 0 < f k) {X m : ℝ} (X0 : 0 < X) (m2 : 2 ≤ m) : (1 - 2 / m) * whole f (1 / X) ≤ ∑ n ∈ range (least f X m) (most f X m), Real.exp (-(1 / X) * energy f n) := by
  have β0 : 0 < 1 / X := by positivity
  rw [range_sum]
  have m0 : 0 < m := by linarith
  -- the smallest number is not above the largest by more than one
  have order : ∀ k, least f X m k ≤ most f X m k + 1 := fun k => by
    by_contra no
    have one := each pos X0 (by linarith : 1 ≤ m) k
    obtain ⟨q0, q1⟩ := factor β0 pos k
    have p := pow_lt_pow_right_of_lt_one₀ q0 q1 (not_le.mp no)
    have d1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨k⟩
    have : 2 / (m * Fintype.card κ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have e : ∏ k, ∑ j ∈ Finset.Icc (least f X m k) (most f X m k), Real.exp (-(1 / X) * f k) ^ j = (∏ k, (Real.exp (-(1 / X) * f k) ^ least f X m k - Real.exp (-(1 / X) * f k) ^ (most f X m k + 1))) * whole f (1 / X) := by
    rw [whole, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => from_to (factor β0 pos k).2 (order k)
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (whole_pos β0 pos).le
  rcases isEmpty_or_nonempty κ with h | h
  · rw [Finset.univ_eq_empty, Finset.prod_empty]
    linarith [show 0 ≤ 2 / m by positivity]
  · have d1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have p := prod_near Finset.univ (ε := 2 / (m * Fintype.card κ)) (by rw [div_le_one (by positivity)]; nlinarith) fun k _ => each pos X0 (by linarith : 1 ≤ m) k
    refine le_trans (le_of_eq ?_) p
    rw [Finset.card_univ]
    field_simp

omit [Fintype κ] [DecidableEq κ] in
/-- The energy of matter and waves together: the matter has the levels `c i`. -/
theorem split (β : ℝ) (c : ι → ℝ) (t : Finset (κ →₀ ℕ)) : ∑ x ∈ t ×ˢ (Finset.univ : Finset ι), Real.exp (-β * (energy f x.1 + c x.2)) = (∑ n ∈ t, Real.exp (-β * energy f n)) * ∑ i, Real.exp (-β * c i) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- No finite set has more than the whole weight. -/
theorem all_at_most (β0 : 0 < β) (pos : ∀ k, 0 < f k) (c : ι → ℝ) (t : Finset ((κ →₀ ℕ) × ι)) : ∑ x ∈ t, Real.exp (-β * (energy f x.1 + c x.2)) ≤ whole f β * ∑ i, Real.exp (-β * c i) := by
  classical
  have sub : t ⊆ t.image Prod.fst ×ˢ (Finset.univ : Finset ι) := fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (Real.exp_pos _).le).trans ?_
  rw [split]
  exact mul_le_mul_of_nonneg_right (at_most β0 pos _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

#print axioms from_to
#print axioms prod_near
#print axioms range_mem
#print axioms weight
#print axioms range_sum
#print axioms factor
#print axioms whole_pos
#print axioms at_most
#print axioms each
#print axioms share
#print axioms split
#print axioms all_at_most
end Geomcount
