import ClockFlow.FluxTile

/-! Sum one separable patch for each ordered pair. The two
orientations give the same physical patch and each contributes half. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Edge I}

def used (A : Edge I) (i : I) := ∑ j, |A i j|

theorem used_mass (h : Skew A) (a b : I) :
    ∑ x : I × I, patch x.1 x.2 (A x.1 x.2/4) (a,b) = mass (used A) A (a,b) := by
  rw [Fintype.sum_prod_type]
  simp only [patch,sum_add_distrib,Prod.mk.injEq,ite_and,sum_ite_eq,mem_univ,if_true]
  by_cases k : a=b
  · subst b
    have d (i : I) : |A i a/4| = |A a i/4| := by rw [h a i,neg_div,abs_neg]
    simp [d,skew_diag h,mass,reserve,used,abs_div,← sum_div,← Complex.ofReal_sum]
    ring
  simp [mass,k,Ne.symm k,h a b,abs_div]
  ring

theorem used_link (h : Skew A) (x y : I × I) :
    (∑ z : I × I, if x = z ∧ y = z.swap then Complex.I * ((A z.1 z.2 / 4 : ℝ) : ℂ) else 0) -
    (∑ z : I × I, if x = z.swap ∧ y = z then Complex.I * ((A z.1 z.2 / 4 : ℝ) : ℂ) else 0) =
    Complex.I * link A x y := by
  simp only [and_comm (a := x = Prod.swap _),ite_and,sum_ite_eq,mem_univ,if_true,link]
  by_cases k : y=x.swap
  · subst y
    simp [h x.1 x.2]
    ring
  have n : x ≠ y.swap := fun e => k (by rw [e,Prod.swap_swap])
  simp [k,n]

theorem patches (h : Skew A) :
    state (used A) A = ∑ x : I × I, tile x.1 x.2 (A x.1 x.2/4) := by
  ext x y : 1
  rw [Matrix.sum_apply]
  simp only [tile,of_apply,sum_sub_distrib,sum_add_distrib]
  erw [add_sub_assoc,used_link h x y]
  rcases x with ⟨a,b⟩
  by_cases k : (a,b) = y
  · subst y
    simp [state,phaseBlock,used_mass h]
  simp [state,phaseBlock,k]

theorem same_product (p : I → ℝ) (h : Budget p A) :
    Separable (diagonal (fun x : I × I => if x.1=x.2 then ((p x.1 - used A x.1 : ℝ) : ℂ) else 0)) := by
  let δ (i : I) : I → ℂ := Pi.single i (1:ℂ)
  have w := mixture δ δ (fun i => p i-used A i) (fun i => sub_nonneg.mpr (h i))
  convert w using 1
  ext x y : 1
  rw [Matrix.sum_apply,sum_eq_single x.1]
  · rcases x with ⟨a,b⟩
    rcases y with ⟨i,j⟩
    by_cases k : a=b
    · subst b
      by_cases s : a=i
      · subst i
        by_cases t : a=j
        · subst j
          simp [δ,product,Pi.single_apply,Complex.real_smul]
        simp [δ,product,Pi.single_apply,t,Ne.symm t]
      simp [δ,product,Pi.single_apply,s,Ne.symm s]
    simp [diagonal_apply,δ,product,Pi.single_apply,k,Ne.symm k]
  · intro i _ n
    simp [δ,product,Pi.single_apply,Ne.symm n]
  simp

end ClockFlow.Flux.Record
