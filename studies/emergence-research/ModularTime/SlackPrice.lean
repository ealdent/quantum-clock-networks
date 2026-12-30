import ModularTime.Slack

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Extra

variable {o : I} {y q : I → ℝ} {s a b : ℝ}

theorem low (b : ℝ) (h : y o = 0) (j : Function.Injective y) (v : q o = b^2)
    (p : 0 < b) :
    price y q 0 b (b/2) = (b^2+1)/2 := by
  have k : (∑ i, mixed y 0 b (b/2) (some i) ^ 2 / shares q (some i)) =
      b^2 / 2 * cost (energy y 0) q := by
    rw [cost,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mixed,shares,Option.elim_some,add_zero,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [price,Fintype.sum_option,k,start_cost h j,v]
  simp only [shares,mixed,Option.elim_none]
  field_simp

theorem spare (b : ℝ) (h : ∀ i, 0 < q i) (s : ℝ) :
    1 < price y q s b (-1) := by
  rw [price,Fintype.sum_option]
  have v : 0 ≤ ∑ i, mixed y s b (-1) (some i)^2 / shares q (some i) :=
    sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (half_pos (h i)).le)
  exact lt_add_of_lt_of_nonneg (by norm_num [mixed,shares]) v

def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem afford (h : y o = 0) (j : Function.Injective y) (v : q o = b^2)
    (p : 0 < b) (l : b^2 < 1) (k : ∀ i, 0 < q i) :
    ∃ (n : ℕ) (a : ℝ), a < b/2 ∧ price y q (eps n) b a = 1 := by
  have w : Continuous (fun s => price y q s b (b/2)) := by
    simp only [price,Fintype.sum_option,mixed,Option.elim_none,Option.elim_some,same_denominator]
    fun_prop
  have d : price y q 0 b (b/2) < 1 := by rw [low _ h j v p];linarith
  have f : ∀ᶠ s : ℝ in 𝓝 0, price y q s b (b/2) < 1 :=
    w.continuousAt.eventually (gt_mem_nhds d)
  obtain ⟨n,e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually f).exists
  have t : Continuous (fun a => price y q (eps n) b a) := by
    simp only [price,Fintype.sum_option,mixed,Option.elim_none,Option.elim_some]
    fun_prop
  obtain ⟨a,r,g⟩ := intermediate_value_Ioo' (show -1 ≤ b/2 by linarith)
      t.continuousOn (show (1:ℝ) ∈ Set.Ioo (price y q (eps n) b (b / 2))
        (price y q (eps n) b (-1)) from ⟨e,spare b k _⟩)
  exact ⟨n,a,r.2,g⟩

end Extra

end ModularTime.Krylov
end
