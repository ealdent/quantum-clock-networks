import SplitPackCount

/-! # Weighted sums of tuples of lattice centers -/
noncomputable section
namespace ADM.Split.Pack
open SplitLimit Cost Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {k n : ℕ}

/-- A lower cutoff of r isolated indices gains r powers of the inverse
square root of the lattice size after fluctuation normalization. -/
theorem weighted_tail (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ,
    (∑ x : Fin k → Site n with r ≤ (isolates x).card, 1 / (count n)^(isolates x).card) ≤
      C * (Real.sqrt (count n))^k / (Real.sqrt (count n))^r := by
  obtain ⟨B,hB,hb⟩ := count_level k
  refine ⟨((k:ℝ)+1) * B,by positivity,fun n r => ?_⟩
  have hn := count_pos n
  have hs : 0 < Real.sqrt (count n) := by positivity
  have hmap : ∀ x ∈ (univ : Finset (Fin k → Site n)), (isolates x).card ∈ range (k+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_isolates_le x))
  rw [sum_filter,←sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _s ∈ range (k+1), B * (Real.sqrt (count n))^k / (Real.sqrt (count n))^r := by
      refine sum_le_sum fun s _ => ?_
      have he (x : Fin k → Site n) (hx : (isolates x).card = s) :
          (if r ≤ (isolates x).card then 1 / (count n)^(isolates x).card else 0) =
            if r ≤ s then 1 / (count n)^s else 0 := by rw [hx]
      rw [sum_congr rfl (fun x hx => he x (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
      split
      next h =>
        rw [←mul_div_assoc,mul_one]
        calc
          _ ≤ (B * (Real.sqrt (count n))^(k+s)) / (count n)^s :=
            div_le_div_of_nonneg_right (hb n s) (by positivity)
          _ = B * (Real.sqrt (count n))^k / (Real.sqrt (count n))^s := by
            have hn' : (count n)^s = (Real.sqrt (count n))^s * (Real.sqrt (count n))^s := by
              rw [←mul_pow,←sq,Real.sq_sqrt hn.le]
            rw [hn',pow_add,←mul_assoc, mul_div_mul_right _ _ (by positivity)]
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (sqrt_count_ge_one n) h)
      rw [mul_zero]
      positivity
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      ring

theorem weighted_sum (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∑ x : Fin k → Site n, 1 / (count n)^(isolates x).card) ≤
      C * (Real.sqrt (count n))^k := by
  obtain ⟨C,hC,h⟩ := weighted_tail k
  exact ⟨C,hC,fun n => by simpa using h n 0⟩

#print axioms weighted_tail
#print axioms weighted_sum
end ADM.Split.Pack
