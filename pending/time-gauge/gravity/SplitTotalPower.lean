import SplitMomentBase

/-! # Expanding powers of noncommuting weighted sums over ordered tuples -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {E ι : Type} [Ring E] [Algebra ℂ E] [Fintype ι]

theorem ordered_power (G : ι → E) (a : ι → ℂ) (k : ℕ) :
    (∑ s, a s • G s)^k = ∑ x : Fin k → ι,
      (∏ i, a (x i)) • (List.ofFn fun i => G (x i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',ih,Finset.sum_mul_sum]
    rw [←(Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      List.ofFn_succ,List.prod_cons,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm]

theorem ordered_test (L : E →ₗ[ℂ] ℂ) (G : ι → E) (a : ι → ℂ) (k : ℕ) :
    L ((∑ s, a s • G s)^k) = ∑ x : Fin k → ι,
      (∏ i, a (x i)) * L (List.ofFn fun i => G (x i)).prod := by
  simp only [ordered_power,map_sum,map_smul,smul_eq_mul]

#print axioms ordered_power
#print axioms ordered_test

end ADM.Split.Moment
