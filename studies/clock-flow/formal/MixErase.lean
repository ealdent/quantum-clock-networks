import ClockFlow.MixChord

/-! Two phase changes cancel a selected coordinate exactly while
keeping the ratios of all other amplitudes unchanged. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem mark_entry (i : I) (z : ℂ) (v : I → ℂ) (a : I) :
    (mask i z *ᵥ v) a = (if a=i then z else 1)*v a := by
  rw [mask,mulVec_diagonal]

theorem marked_sum (h : column C v) (k : I) (z : ℂ) :
    Flux.bracket v (mask k z *ᵥ v) = 1 + (z-1)*(mass v k:ℂ) := by
  have e (i : I) : conj (v i) * (mask k z *ᵥ v) i =
      conj (v i)*v i + if i=k then (z-1)*(mass v k:ℂ) else 0 := by
    rw [mark_entry]
    by_cases a : i=k
    · subst i
      rw [if_pos rfl,if_pos rfl,mass,Complex.normSq_eq_conj_mul_self]
      ring
    simp [a]
  rw [Flux.bracket]
  simp only [e,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  rw [← Flux.bracket,h.normalized]

theorem erase_light (h : column C v) {k : I} (p : mass v k ≤ 1/2) :
    ∃ w, column C w ∧ w k=0 ∧ ∀ l, l≠k → (w l=0 ↔ v l=0) := by
  obtain ⟨a,b,c,d⟩ := remove_phase p
  have m := (h.move (.phase k b)).move (h.turn (z:=conj a) (by rw [Complex.normSq_conj,b]))
  have sub (l : I) : (shift v (conj a) *ᵥ (mask k a *ᵥ v)) l =
      ((if l=k then a else 1)-a)*v l := by
    rw [shift_action,marked_sum h,mark_entry]
    linear_combination v l*d
  refine ⟨_,m,by rw [sub,if_pos rfl,sub_self,zero_mul],fun l t => ?_⟩
  rw [sub,if_neg t,mul_eq_zero,or_iff_right (sub_ne_zero.mpr (Ne.symm c))]

theorem erase (h : column C v) (n : i≠j) (a : v i≠0) (b : v j≠0)
    {k : I} (x : i≠k) (y : j≠k) :
    ∃ w, column C w ∧ w i≠0 ∧ w j≠0 ∧ w k=0 ∧ ∀ l, v l=0 → w l=0 := by
  obtain ⟨w,u,q,r,p,z⟩ := concentrate h n a b
  obtain ⟨t,s,g,e⟩ := erase_light u (k:=k) (by linarith [u.pair_bound x])
  refine ⟨_,s,fun h => q ((e i x).mp h),fun h => r ((e j y).mp h),g,?_⟩
  intro l f
  by_cases d : l=k
  · rwa [d]
  exact (e l d).mpr (z _ f)

end ClockFlow.Mixing
