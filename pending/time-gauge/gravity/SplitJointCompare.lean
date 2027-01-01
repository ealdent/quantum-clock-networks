import SplitJointSite

/-! # Ordered products with distinct lapse weights -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (Frequency side)
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

section Expansion
variable {E ι : Type} [Ring E] [Algebra ℂ E] [Fintype ι] {k : ℕ}

/-- Expand a product of sums with different scalar weights at every slot.
The factors in E retain their original order. -/
theorem ordered_mixed (G : ι → E) (a : Fin k → ι → ℂ) :
    (List.ofFn fun i => ∑ s, a i s • G s).prod =
      ∑ x : Fin k → ι, (∏ i, a i (x i)) • (List.ofFn fun i => G (x i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,ih,Finset.sum_mul_sum]
    rw [←(Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      List.ofFn_succ,List.prod_cons,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm]

theorem ordered_mixed_test (L : E →ₗ[ℂ] ℂ) (G : ι → E) (a : Fin k → ι → ℂ) :
    L (List.ofFn fun i => ∑ s, a i s • G s).prod =
      ∑ x : Fin k → ι, (∏ i, a i (x i)) * L (List.ofFn fun i => G (x i)).prod := by
  simp only [ordered_mixed,map_sum,map_smul,smul_eq_mul]

end Expansion

variable {k : ℕ}

/-- Absorb the sampled lapse factors into the error. The remaining weight
is the constant lapse, so the original tuple count applies unchanged. -/
theorem sum_mixed_error (f : Fin k → R) {C : ℝ} (hc : 0 < C)
    (p : (j : ℕ) → (Fin k → Site (W.index j)) → ℂ)
    (h : ∀ j x, ‖p j x‖ ≤ (C / (side j:ℝ)) * (1 / (count (W.index j))^(Pack.isolates x).card)) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, ‖∑ x : Fin k → Site (W.index j),
      (∏ i, weight (f i) j (x i)) * p j x‖ ≤ D / (side j:ℝ) := by
  choose M hM hm using fun i => sample_bound (f i)
  let q (j : ℕ) (x : Fin k → Site (W.index j)) :=
    (∏ i, (sample (W.index j) (f i) (x i) : ℂ)) * p j x
  have hB : 0 < ∏ i, M i := prod_pos fun i _ => hM i
  obtain ⟨D,hD,hd⟩ := sum_error k 1 (mul_pos hB hc) q (by
    intro j x
    unfold q
    rw [norm_mul,norm_prod,mul_div_assoc,mul_assoc]
    have hb : (∏ i, ‖(sample (W.index j) (f i) (x i) : ℂ)‖) ≤ ∏ i, M i :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact hm i _ _)
    exact mul_le_mul hb (h j x) (norm_nonneg _) hB.le)
  refine ⟨D,hD,fun j => ?_⟩
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) (hd j)
  intro x _
  simp only [q,weight,sample,map_one,Complex.ofReal_one,mul_one,prod_mul_distrib,mul_assoc]

theorem compare_joint (f : Fin k → R) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, ‖gram u ((List.ofFn fun i => A (f i) j).prod v) -
      siteJoint j (List.ofFn f) * gram u v‖ ≤ D / (side j:ℝ) := by
  obtain ⟨B,hB,h⟩ := all_cells k u v
  let p (j : ℕ) (x : Fin k → Site (W.index j)) :=
    Cloud.test u v (List.ofFn fun i => cell j (x i)).prod -
    Cloud.test 1 1 (List.ofFn fun i => K (W.index j) (x i)).prod * gram u v
  obtain ⟨D,hD,hd⟩ := sum_mixed_error f hB p h
  refine ⟨D,hD,fun j => ?_⟩
  rw [←Cloud.test_apply]
  simp only [A_weighted,siteJoint,List.map_ofFn,Function.comp_def,siteObservable]
  rw [ordered_mixed_test,ordered_mixed_test,Finset.sum_mul,←Finset.sum_sub_distrib]
  simpa only [p,mul_sub,mul_assoc] using hd j

#print axioms ordered_mixed
#print axioms ordered_mixed_test
#print axioms sum_mixed_error
#print axioms compare_joint
end ADM.Split.Moment
