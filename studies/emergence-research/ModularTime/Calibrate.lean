import ModularTime.Offset

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

variable [Nontrivial I] {y q : I → ℝ} {o : I}

omit [Fintype I] [DecidableEq I] [Nontrivial I] in
theorem ge_zero (a : y o = 0) (p : ∀ j, j ≠ o → 0 < y j) (i : I) :
    0 ≤ y i := by
  by_cases m : i = o
  · rw [m,a]
  exact (p i m).le

theorem grows (a : y o = 0) (p : ∀ j, j ≠ o → 0 < y j)
    (l : ∀ i, 0 < q i) : StrictMonoOn (fun s => cost (energy y s) q) (Set.Ici 0) := by
  intro s h t _ v
  exact sum_lt_sum (fun j _ => div_le_div_of_nonneg_right
    (card_sqr_le (ge_zero a p) h v.le j) (l _).le)
    ⟨o,mem_univ _,div_lt_div_of_pos_right (card_lt a p h v) (l o)⟩

theorem high (a : y o = 0) (p : ∀ j, j ≠ o → 0 < y j)
    (l : ∀ i, 0 < q i) {M : ℝ} (w : 0 < M) :
    ∃ s : ℝ, 0 < s ∧ M < cost (energy y s) q := by
  obtain ⟨j,m⟩ := other o
  let s := M*q o*y j
  have u := p j m
  have v := l o
  have B : 0 < s := by unfold s;positivity
  have k : 1+M*q o ≤ card (energy y s) o := by
    let r := fun k => (s+y k) / y k
    let T := (univ.erase o).erase j
    have h : 1 ≤ ∏ i ∈ T, r i := by
      have v1 (i : I) (b : i ∈ T) : 1 ≤ r i :=
        (one_le_div (p i (mem_erase.mp (mem_erase.mp b).2).1)).mpr (by linarith)
      simpa using prod_le_prod (fun _ _ => zero_le_one) v1
    rw [same_denominator]
    simp only [a,sub_zero]
    have g : r j = 1+M*q o := by
      unfold r s
      rw [div_eq_iff u.ne']
      ring
    rw [← mul_prod_erase _ r (mem_erase.mpr ⟨m,mem_univ _⟩),g]
    exact le_mul_of_one_le_right (by positivity) h
  refine ⟨s,B,lt_of_lt_of_le ?_ (single_le_sum
    (f := fun i => card (energy y s) i^2/q i)
    (fun i _ => div_nonneg (sq_nonneg _) (l i).le) (mem_univ o))⟩
  rw [lt_div_iff₀ v]
  nlinarith [mul_pos w v]

/-- A unique common positive shift realizes any ratio above
the reciprocal of the lowest population. -/
theorem fits (a : y o = 0) (p : ∀ j, j ≠ o → 0 < y j) (j : Function.Injective y)
    (l : ∀ i, 0 < q i) {M : ℝ} :
    (∃! s : ℝ, 0 < s ∧ cost (energy y s) q = M) ↔ 1/q o < M := by
  constructor
  · rintro ⟨s,⟨b,rfl⟩,_⟩
    rw [← start_cost a j q]
    exact grows a p l (Set.mem_Ici.mpr (le_refl _)) b.le b
  intro m
  obtain ⟨s,h,k⟩ := high a p l ((one_div_pos.mpr (l o)).trans m)
  obtain ⟨t,g,v⟩ := intermediate_value_Ioo h.le (cont y q).continuousOn
    (show M ∈ Set.Ioo (cost (energy y 0) q) (cost (energy y s) q) from ⟨by rwa [start_cost a j],k⟩)
  exact ⟨t,⟨g.1,v⟩,fun _ w => (grows a p l).injOn w.1.le g.1.le (w.2.trans v.symm)⟩

end ModularTime.Krylov
end
