import ModularTime.Heavy

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

def energy (y : I → ℝ) (s : ℝ) (i : I) := s + y i

variable {y q : I → ℝ} {s t : ℝ} {o : I}

omit [Fintype I] [DecidableEq I] in
theorem distinct (p : Function.Injective y) (s : ℝ) : Function.Injective (energy y s) := by
  intro i j h
  exact p (add_left_cancel h)

theorem same_denominator (y : I → ℝ) (s : ℝ) (i : I) :
    card (energy y s) i =
    ∏ j ∈ univ.erase i, (s+y j)/(y j-y i) := by
  simp only [card,energy,add_sub_add_left_eq_sub]

theorem cont (y q : I → ℝ) : Continuous (fun t => cost (energy y t) q) := by
  simp only [cost,same_denominator]
  fun_prop

theorem start_cost (a : y o = 0) (p : Function.Injective y) (q : I → ℝ) :
    cost (energy y 0) q = 1/q o := by
  rw [cost,sum_eq_single o]
  · have r : card (energy y 0) o = 1 := by
      rw [same_denominator]
      apply prod_eq_one
      intro j h
      have v : y j ≠ 0 := by rw [← a];exact p.ne (mem_erase.mp h).1
      rw [a,sub_zero,zero_add,div_self v]
    rw [r,one_pow]
  · intro j _ m
    have k : card (energy y 0) j = 0 := by
      rw [same_denominator]
      exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm m,mem_univ _⟩) (by simp [a])
    simp [k]
  simp

theorem card_sqr_le (l : ∀ i, 0 ≤ y i) (b : 0 ≤ s) (v : s ≤ t) (i : I) :
    card (energy y s) i ^ 2 ≤ card (energy y t) i ^ 2 := by
  rw [same_denominator,same_denominator,← prod_pow,← prod_pow]
  refine prod_le_prod (fun _ _ => sq_nonneg _) ?_
  intro j _
  rw [div_pow,div_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg b (l _)) (by linarith) _) (sq_nonneg _)

theorem card_lt [Nontrivial I] (a : y o = 0) (p : ∀ j, j ≠ o → 0 < y j)
    (b : 0 ≤ s) (v : s < t) : card (energy y s) o ^ 2 < card (energy y t) o ^ 2 := by
  rw [same_denominator,same_denominator,← prod_pow,← prod_pow]
  simp only [a,sub_zero]
  refine prod_lt_prod_of_nonempty ?_ ?_ (rest _)
  · intro j h
    have k := p j (mem_erase.mp h).1
    positivity
  intro j h
  have k := p j (mem_erase.mp h).1
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by linarith) k)
    (by positivity) (by decide)

end ModularTime.Krylov
end
