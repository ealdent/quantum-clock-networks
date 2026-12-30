import ModularTime.EscapePlan

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Extra

variable [Nontrivial I] {α p : ℝ}

/-- One spare direction can suffice for perfect distinguishability,
even if the observer must contain all previous derivatives. -/
theorem one_more (o : I) (u : 0 < α) (v : α < p) (w : p < 1) :
    ∃ (x q : Option I → ℝ) (t : ℝ),
      Function.Injective x ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < q i) ∧
      (∑ i, q i = 1) ∧ 0 < t ∧ setup x q α p (Fintype.card I) ∧
      visible q (dephase x t) = 1 := by
  let b := Real.sqrt (α/p)
  let q := prescribed o (α/p)
  have r := u.trans v
  have l := div_pos u r
  have y := (div_lt_one r).mpr v
  have e : b^2 = α/p := Real.sq_sqrt l.le
  obtain ⟨k,n⟩ := distribution o l y
  have c : q o = b^2 := by simp [e,q,prescribed]
  have z : 0 < b := Real.sqrt_pos.mpr l
  obtain ⟨N,a,h,g⟩ := afford (band0 o) (different o) c z (by rwa [e]) k
  have j := inject (different o) (base o) (epspos N)
  have p' := positive (base o) (epspos N)
  obtain ⟨K,U⟩ := budgets k n
  refine ⟨_,shares q,stride N,j,p',K,U,by unfold stride;positivity,
    extend u r w p' K U (u := mixed (band o) (eps N) b a) g Fintype.card_pos
      (fun _ => missed (different o)) ?_,cancel o N n⟩
  intro f
  rw [← Fintype.card_option] at f
  have f0 : moments (onMore (band o) (eps N)) (mixed (band o) (eps N) b a) b := f
  have t : a = b * card (onMore (band o) (eps N)) none :=
    (interpolated j).mp f0 none
  have A := amplified (p' none) (higher (base o) (epspos N))
  nlinarith

end Extra

end ModularTime.Krylov
end
