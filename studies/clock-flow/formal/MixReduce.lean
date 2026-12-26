import ClockFlow.MixPivot
import ClockFlow.PairEliminate

/-! Reduce one column of a block unitary. Controls stay within
the same blocks and leave previously reduced columns fixed. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

def inside (C : Kit I) (U : Local I) := ∀ ⦃i j⦄, U i j ≠ 0 → link C i j

theorem inside.mul (a : inside C U) (b : inside C V) : inside C (U*V) := by
  intro i j z
  obtain ⟨l,p,q⟩ := via z
  exact (a p).trans (b q)

theorem clear (U : Local I) (i : I) (D : Finset I) (d : i∉D) (k : ∀ j ∈ D, link C i j) :
    ∃ W, Made C W ∧ (∀ j ∈ D, (W*U) j i=0) ∧ (∀ j, j≠i → j∉D → Fixed W j) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,.one,by simp,fun _ _ _ _ => Matrix.one_apply⟩
  | @insert j D _ ih =>
    obtain ⟨a,b⟩ : i≠j ∧ i∉D := by simpa using d
    obtain ⟨V,v,p,q⟩ := ih b (fun l h => k l (mem_insert_of_mem h))
    obtain ⟨W,w,u,f⟩ := eliminate_pair (k _ (mem_insert_self j D)) a ((V*U) i i) ((V*U) j i)
    refine ⟨_,w.mul v,?_,?_⟩
    · intro l r
      rw [Matrix.mul_assoc]
      rcases mem_insert.mp r with e|e
      · subst l
        rw [two_rows a f]
        exact u
      have m : l≠i := fun g => b (g ▸ e)
      by_cases t : l=j
      · subst l
        rw [two_rows a f]
        exact u
      exact (fixed_value w.unit (f _ m t) (fun r => (V*U) r i)).trans (p l e)
    intro l r t
    obtain ⟨s,m⟩ : l≠j ∧ l∉D := by simpa using t
    exact fixed_mul (f _ r s) (q _ r m)

theorem block_fix (h : Reversible U) (a : inside C U) (i : I) :
    ∃ W, Made C W ∧ inside C W ∧ Fixed (W*U) i ∧
      (∀ j, Fixed U j → Fixed (W*U) j) := by
  classical
  by_cases u : Fixed U i
  · exact ⟨1,.one,fun _ _ => id_link,by rwa [one_mul],fun _ g => by rwa [one_mul]⟩
  let D := univ.filter (fun j => j≠i ∧ ¬ Fixed U j ∧ link C i j)
  have d (j) : j∈D ↔ j≠i ∧ ¬ Fixed U j ∧ link C i j := by simp [D]
  obtain ⟨V,g,p,f⟩ := clear U i D (by simp [D]) (fun j t => ((d j).mp t).2.2)
  have k (j) (q : ¬link C i j) : Fixed V j :=
    f j (by rintro rfl; exact q (.refl _)) (by simp [D,q])
  have l : inside C V := by
    intro x y n
    by_cases b : link C i x
    · by_cases c : link C i y
      · exact b.symm.trans c
      by_cases w : x=y
      · subst y; exact .refl _
      exact False.elim (n (by rw [k y c x,if_neg w]))
    by_cases w : x=y
    · subst y; exact .refl _
    exact False.elim (n (by rw [fixed_row g.unit (k x b),if_neg w]))
  have stay (j) (r : Fixed U j) : Fixed (V*U) j := by
    have b : j≠i := by rintro rfl; contradiction
    exact fixed_mul (f _ b (by simp [D,r])) r
  have zeros (j) (b : j≠i) : (V*U) j i=0 := by
    by_cases r : Fixed U j
    · rw [fixed_row (rev_mul g.unit h) (stay _ r),if_neg b]
    by_cases c : link C i j
    · exact p _ ((d j).mpr ⟨b,r,c⟩)
    by_contra n
    exact c ((l.mul a n).symm)
  have t := concentrated (rev_mul g.unit h) i zeros
  let z := conj ((V*U) i i)
  have r : Complex.normSq z = 1 := by
    apply Complex.ofReal_injective
    unfold z
    rw [Complex.normSq_conj,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
    exact t
  refine ⟨_,(Made.phase i r).mul g,inside.mul (fun _ _ => mask_link) l,?_,?_⟩
  · intro j
    rw [Matrix.mul_assoc,mask,diagonal_mul]
    by_cases e : j=i
    · subst j
      simpa [z] using t
    simp [e,zeros j e]
  intro j q
  rw [Matrix.mul_assoc]
  exact fixed_mul (mask_fix _ (by rintro rfl; contradiction)) (stay j q)

end ClockFlow.Mixing
