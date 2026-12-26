import ClockFlow.MixPlane

/-! Moving two amplitudes through an allowed unitary cannot
separate a mixable pair into disconnected classes. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem from_gate (h : Made C U) (k : I) (a : U i k ≠ 0) (b : U j k ≠ 0) :
    together C i j := ⟨_,⟨U,k,h,fun _ => rfl⟩,a,b⟩

theorem together.refl (C : Kit I) (i : I) : together C i i :=
  from_gate .one i (by simp) (by simp)

theorem together.symm (h : together C i j) : together C j i := by
  obtain ⟨v,c,a,b⟩ := h
  exact ⟨v,c,b,a⟩

theorem two_terms (n : i≠j) (h : thin v i j) (U : Local I) (k : I) :
    (U *ᵥ v) k = U k i*v i + U k j*v j := by
  rw [mulVec,dotProduct]
  have g : ∑ x ∈ ({i,j} : Finset I), U k x*v x = U k i*v i + U k j*v j := by rw [sum_pair n]
  rw [← g]
  symm
  apply sum_subset (subset_univ _)
  intro l _ t
  obtain ⟨x,y⟩ : l≠i ∧ l≠j := by simpa using t
  rw [h l x y,mul_zero]

theorem together.push (h : together C i j) (g : Made C U) {a b : I}
    (x : U a i ≠ 0) (y : U b j ≠ 0) : together C a b := by
  by_cases z : i=j
  · subst j
    exact from_gate g i x y
  by_cases p : U a j=0
  · by_cases q : U b i=0
    · obtain ⟨v,u,r,s,t⟩ := thin_pair h z
      refine ⟨_,u.move g,?_,?_⟩
      · rw [two_terms z t,p,zero_mul,add_zero]
        exact mul_ne_zero x r
      rw [two_terms z t,q,zero_mul,zero_add]
      exact mul_ne_zero y s
    exact from_gate g i x q
  exact from_gate g j p y

theorem together.trans {k : I} (h : together C i j) (r : together C j k) :
    together C i k := by
  by_cases u : i=j
  · exact u.symm ▸ r
  by_cases a : i=k
  · exact a ▸ together.refl _ _
  by_cases b : j=k
  · exact b ▸ h
  obtain ⟨V,g,_,v,f⟩ := aim h.symm (Ne.symm u) 0 1 (by simp)
  exact r.push g (by rw [v]; exact one_ne_zero)
    (by rw [f k (Ne.symm b) (Ne.symm a) k,if_pos rfl]; exact one_ne_zero)

end ClockFlow.Mixing
