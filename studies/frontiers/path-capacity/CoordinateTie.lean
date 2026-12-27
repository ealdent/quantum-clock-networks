import Frontiers.path_capacity.extensions.OrderedMoments

/-! The connected version of the convex hull theorem (Fenchel,
Bunt, Eggleston). Scale the affine coordinates by the original positive
weights. A switch of the largest scaled coordinate forces a tie. -/
namespace PathMoments
open Set MeasureTheory Module
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] {S : Set E}

theorem equal_max [Nontrivial ι] (b : AffineBasis ι ℝ E) (a : ∀ i, b i ∈ S)
    (h : IsPreconnected S) {p : ι → ℝ} (u : ∀ i, 0 < p i) :
    ∃ y ∈ S, ∃ B : ℝ, 0 < B ∧ (∀ i, b.coord i y ≤ B * p i) ∧
      ∃ i j, i ≠ j ∧ b.coord i y = B * p i ∧ b.coord j y = B * p j := by
  classical
  obtain ⟨i,k,v⟩ := exists_pair_ne ι
  let f := fun (j : ι) (x : E) => b.coord j x / p j
  have c (j) : Continuous (f j) :=
    (b.coord j).continuous_of_finiteDimensional.div_const _
  let J := Finset.univ.erase i
  have m : k ∈ J := Finset.mem_erase.mpr ⟨v.symm,Finset.mem_univ _⟩
  have n : J.Nonempty := ⟨k,m⟩
  let g := J.sup' n f
  have d : Continuous g := Continuous.finset_sup' n (fun j _ => c j)
  have t : f i (b k) ≤ g (b k) := by
    rw [show g (b k) = _ from Finset.sup'_apply n f (b k)]
    exact le_trans (show f i (b k) ≤ f k (b k) by
      simp [f,v,(u k).le]) (Finset.le_sup' (fun j => f j (b k)) m)
  have r : g (b i) ≤ f i (b i) := by
    rw [show g (b i) = _ from Finset.sup'_apply n f (b i)]
    exact Finset.sup'_le n _ fun j w => by
      simp [f,(Finset.mem_erase.mp w).1,(u i).le]
  obtain ⟨y,l,e⟩ := h.intermediate_value₂ (a k) (a i) (c i).continuousOn d.continuousOn t r
  rw [show g y = _ from Finset.sup'_apply n f y] at e
  obtain ⟨j,hj,z⟩ := Finset.exists_mem_eq_sup' n (fun j => f j y)
  let B := f i y
  have bound (q : ι) : b.coord q y ≤ B * p q := by
    apply (div_le_iff₀ (u q)).mp
    by_cases m : q = i
    · subst q;exact le_rfl
    exact (Finset.le_sup' (fun j => f j y)
      (Finset.mem_erase.mpr ⟨m,Finset.mem_univ q⟩)).trans_eq e.symm
  have pos : 0 < B := by
    by_contra! non
    have x := Finset.sum_nonpos (s:=Finset.univ) (fun q _ =>
      (bound q).trans (mul_nonpos_of_nonpos_of_nonneg non (u q).le))
    rw [b.sum_coord_apply_eq_one y] at x
    exact one_pos.not_ge x
  exact ⟨y,l,B,pos,bound,i,j,(Finset.mem_erase.mp hj).1.symm,
    (div_eq_iff (u i).ne').mp rfl,(div_eq_iff (u j).ne').mp (e.trans z).symm⟩

end
end PathMoments
