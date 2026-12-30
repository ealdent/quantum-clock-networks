import ModularTime.Aligned

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Visible signals in rank at least two, with the least energy
at label o. "has_reading" is the normalized mixed moment condition. -/
def reaches (o : I) (α p : ℝ) := {z : ℝ | ∃ (x q : I → ℝ) (t : ℝ),
    Function.Injective x ∧ (∀ j, j ≠ o → x o < x j) ∧ (∀ i, 0 < x i) ∧
    (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧ has_reading x q (Real.sqrt (α/p)) ∧
    visible q (dephase x t) = z}

variable [Nontrivial I] {α p : ℝ} (o : I)
  (a : 0 < α) (b : 0 < p)

include a b

theorem example_signal {m : ℝ} (l : α/p < m) (v : m < 1) :
    1-(2*m-1)^2 ∈ reaches o α p := by
  obtain ⟨k,n⟩ := distribution o ((div_pos a b).trans l) v
  have e : prescribed o m o = m := by simp [prescribed]
  obtain ⟨s,⟨h,w⟩,_⟩ := (possible (odd0 o) (oddpos o) (odd_inj o) k n a b).mpr (by rwa [e])
  refine ⟨energy (oddLine o) s,prescribed o m,Real.pi,distinct (odd_inj o) s,?_,?_,k,n,w,?_⟩
  · intro i g
    rw [energy,energy,odd0,add_zero]
    exact lt_add_of_pos_right _ (oddpos o i g)
  · exact fun _ => add_pos_of_pos_of_nonneg h (ge_zero (odd0 o) (oddpos o) _)
  rw [origin_shift,aligned o _ n,e]

theorem full (h : α/p < 1/2) : IsGreatest (reaches o α p) 1 := by
  refine ⟨by simpa using example_signal o a b h (by norm_num),?_⟩
  rintro _ ⟨x,q,t,_,_,_,_,_,_,rfl⟩
  exact sub_le_self _ (sq_nonneg _)

theorem ceiling (h : 1/2 ≤ α/p) {z : ℝ} (u : z ∈ reaches o α p) :
    z < 1-(2*(α/p)-1)^2 := by
  obtain ⟨x,q,t,j,m,w,g,n,k,rfl⟩ := u
  have r := div_pos a b
  have e := bound (w o) m g n (only j w (Real.sqrt_pos.mpr r).ne' k)
    (by rwa [Real.sq_sqrt r.le]) t
  rwa [Real.sq_sqrt r.le] at e

theorem sharp (l : α < p) (h : 1/2 ≤ α/p) :
    IsLUB (reaches o α p) (1-(2*(α/p)-1)^2) := by
  refine ⟨fun _ k => (ceiling o a b h k).le,?_⟩
  intro w k
  by_contra! u
  have v : Continuous (fun x : ℝ => 1-(2*x-1)^2) := by fun_prop
  have q : ∀ᶠ x : ℝ in 𝓝 (α/p), w < 1-(2*x-1)^2 :=
    v.continuousAt.eventually (lt_mem_nhds u)
  obtain ⟨m,e,f,g⟩ := (q.and (gt_mem_nhds (div_lt_one b |>.mpr l))).exists_gt
  exact (not_le_of_gt f) (k (example_signal o a b e g))

end ModularTime.Krylov
end
