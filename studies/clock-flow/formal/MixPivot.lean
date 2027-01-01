import ClockFlow.MixRelation

/-! Two-row elimination from a reachable unit vector. Orthogonal
columns determine the second row up to an irrelevant phase. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem fixed_adj (h : Made C U) (p : Fixed U i) : Fixed Uᴴ i := by
  intro k
  rw [conjTranspose_apply,fixed_row h.unit p k]
  by_cases n : i=k <;> simp [n,Ne.symm]

theorem fixed_value (h : Reversible U) (f : Fixed U i) (v : I → ℂ) :
    (U *ᵥ v) i = v i := by
  simp [mulVec,dotProduct,fixed_row h f,ite_mul]

theorem aimed.clear {x y : ℂ} (h : aimed C i j x y) (n : i≠j) :
    ∃ W, Made C W ∧ W j i*x+W j j*y=0 ∧ (∀ k, k≠i → k≠j → Fixed W k) := by
  obtain ⟨V,u,rfl,rfl,f⟩ := h
  have w : thin (fun k => V k i) i j := by
    intro k a b
    change V k i = 0
    rw [fixed_row u.unit (f k a b),if_neg a]
  refine ⟨_,u.adj,?_,fun k a b => fixed_adj u (f k a b)⟩
  rw [← two_terms n w]
  change (Vᴴ*V) j i = 0
  rw [u.unit.1,one_apply_ne n.symm]

theorem eliminate_pair (h : link C i j) (n : i≠j) (x y : ℂ) :
    ∃ W, Made C W ∧ W j i*x+W j j*y=0 ∧ (∀ k, k≠i → k≠j → Fixed W k) := by
  by_cases z : y=0
  · exact ⟨1,.one,by simp [z,n.symm],fun _ _ _ _ => Matrix.one_apply⟩
  let r := Real.sqrt (Complex.normSq x + Complex.normSq y)
  have a : 0 < Complex.normSq x + Complex.normSq y :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr z)
  have q : r * r = Complex.normSq x + Complex.normSq y :=
    Real.mul_self_sqrt a.le
  have p : r ≠ 0 := (Real.sqrt_pos.mpr a).ne'
  have k : Complex.normSq (x/r) + Complex.normSq (y/r) = 1 := by
    rw [map_div₀,map_div₀,← add_div,Complex.normSq_ofReal,q,div_self a.ne']
  obtain ⟨W,u,v,t⟩ := (aim h.co n _ _ k).clear n
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_zero_iff] at v
  exact ⟨W,u,v.resolve_right (Complex.ofReal_ne_zero.mpr p),t⟩

theorem two_rows (n : i≠j) (k : ∀ a, a≠i → a≠j → Fixed U a)
    (V : Local I) (s : I) :
    (U*V) j s = U j i*V i s + U j j*V j s := by
  have d : ∑ x ∈ ({i,j} : Finset I), U j x*V x s = U j i*V i s + U j j*V j s :=
    sum_pair n
  rw [Matrix.mul_apply,← d]
  symm
  apply sum_subset (subset_univ _)
  intro l _ p
  obtain ⟨x,y⟩ : l≠i ∧ l≠j := by simpa using p
  rw [k l x y j,if_neg y.symm,zero_mul]

end ClockFlow.Mixing
