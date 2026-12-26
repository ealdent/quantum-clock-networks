import ClockFlow.MixBalance

/-! From one balanced column, hit an arbitrary prescribed pair of
complex amplitudes while fixing all other labels. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem match_phase (x y : ℂ) (h : Complex.normSq x=Complex.normSq y) :
    ∃ z : ℂ, Complex.normSq z=1 ∧ z*x=y := by
  by_cases g : x=0
  · rw [g,Complex.normSq_zero] at h
    exact ⟨1,Complex.normSq_one,by rw [g,Complex.normSq_eq_zero.mp h.symm,mul_zero]⟩
  have p := (Complex.normSq_pos.mpr g).ne'
  refine ⟨y/x,?_,div_mul_cancel₀ y g⟩
  rw [map_div₀,← h,div_self p]

omit [Fintype I] in
theorem mask_fix (z : ℂ) (h : j≠i) : Fixed (mask i z) j := by
  intro l
  by_cases a : l=j <;> simp [mask,a,h]

def aimed (C : Kit I) (i j : I) (x y : ℂ) :=
  ∃ U, Made C U ∧ U i i=x ∧ U j i=y ∧ (∀ k, k≠i → k≠j → Fixed U k)

theorem aim (h : together C i j) (n : i≠j) (x y : ℂ)
    (a : Complex.normSq x+Complex.normSq y=1) : aimed C i j x y := by
  obtain ⟨v,u,d,r⟩ := balanced h n
  have q : mass v i=1/2 := by linarith [thin_sum u n d]
  obtain ⟨U,m,t,w,f⟩ := tune u n (t:=Complex.normSq y)
    (by rw [q,r]; norm_num) (Complex.normSq_nonneg _)
    (by rw [q,r]; linarith [Complex.normSq_nonneg x]) d
  have b := thin_sum (C:=C) (v:=fun l => U l i) ⟨U,i,m,fun _ => rfl⟩ n t
  unfold mass at b
  obtain ⟨s,p,l⟩ := match_phase (U i i) x (by linarith)
  obtain ⟨r,g,k⟩ := match_phase _ _ w
  refine ⟨_,(Made.phase i p).mul ((Made.phase j g).mul m),?_,?_,?_⟩
  · simp [mask,diagonal_mul,n,l]
  · simp [mask,diagonal_mul,n.symm,k]
  exact fun l a b => fixed_mul (mask_fix _ a) (fixed_mul (mask_fix _ b) (f _ a b))

end ClockFlow.Mixing
