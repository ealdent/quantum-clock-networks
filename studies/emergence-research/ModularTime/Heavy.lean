import ModularTime.GroundWeight

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

variable [Nontrivial I]
  {x q : I → ℝ} {o : I} {b : ℝ} {c d : I → ℂ}

omit [Fintype I] [DecidableEq I] in
theorem other (i : I) : ∃ j : I, j ≠ i := exists_ne i

theorem rest (i : I) : (univ.erase i).Nonempty := by
  obtain ⟨j,h⟩ := other i
  exact ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩⟩

theorem amplified (v : 0 < x o) (u : ∀ j, j ≠ o → x o < x j) :
    1 < card x o := by
  have k (j) (w : j ∈ univ.erase o) : (1:ℝ) < x j / (x j-x o) := by
    rw [one_lt_div (sub_pos.mpr (u j (mem_erase.mp w).1))]
    linarith
  simpa [card] using prod_lt_prod_of_nonempty
    (fun _ _ => (zero_lt_one : (0:ℝ) < 1)) k (rest _)

theorem strict (v : 0 < x o) (u : ∀ j, j ≠ o → x o < x j)
    (n : ∀ i, 0 < q i) : 1 / q o < cost x q := by
  have a := amplified v u
  exact (div_lt_div_of_pos_right (show (1:ℝ) < card x o^2 by nlinarith) (n o)).trans_le
    (single_le_sum (f := fun i => card x i^2 / q i)
      (fun j _ => div_nonneg (sq_nonneg _) (n j).le) (mem_univ o))

theorem necessity (v : 0 < x o) (u : ∀ j, j ≠ o → x o < x j)
    (n : ∀ i, 0 < q i) (y : b^2 * cost x q = 1) : b^2 < q o := by
  have c := strict v u n
  have a : 0 < cost x q := (one_div_pos.mpr (n o)).trans c
  have w : b^2 = 1 / cost x q := (eq_div_iff a.ne').mpr y
  rw [w,div_lt_iff₀ a]
  nlinarith [div_lt_iff₀ (n o) |>.mp (strict v u n)]

/-- The lowest compressed energy has strictly more weight in
the conditional ground state than the squared ratio of overlaps. -/
theorem heavy (p : Function.Injective x) (l : ∀ i, 0 < x i)
    (u : ∀ j, j ≠ o → x o < x j) (k : b ≠ 0) (m : matching x c d b)
    (n : ∑ i, population c i = 1) : b^2 < population d o :=
  necessity (l o) u (positive_weights p l k m) (ratio p l k m n)

end ModularTime.Krylov
end
