import ClockFlow.FluxBudget

/-! At most a two-dimensional coherent block per unordered pair.
Unused row mass goes into two identical labels. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]
  {A : Edge I} {p : I → ℝ}

def reserve (p : I → ℝ) (A : Edge I) (i : I) := p i - ∑ j, |A i j|/2
def mass (p : I → ℝ) (A : Edge I) (x : I × I) :=
  |A x.1 x.2|/2 + if x.1 = x.2 then reserve p A x.1 else 0
def link (A : Edge I) : Edge (I × I) := fun x y =>
  if y = x.swap then A x.1 x.2/2 else 0
def state (p : I → ℝ) (A : Edge I) := phaseBlock (mass p A) (link A)

omit [DecidableEq I] in
theorem reserve_nonneg (b : Budget (fun i => 2*p i) A) (i : I) :
    0 ≤ reserve p A i := by
  rw [reserve,← sum_div]
  linarith [b i]

theorem mass_sum (p : I → ℝ) (A : Edge I) (i : I) :
    ∑ j, mass p A (i,j) = p i := by
  simp [mass,reserve,sum_add_distrib]

theorem mass_symm (p : I → ℝ) (h : Skew A) (i j : I) :
    mass p A (j,i) = mass p A (i,j) := by
  by_cases e : i=j
  · subst j; rfl
  simp [mass,h i j,e,Ne.symm e]

omit [Fintype I] in
theorem link_skew (h : Skew A) : Skew (link A) := by
  intro x y
  by_cases t : y=x.swap
  · subst y
    simp [link,h x.1 x.2,neg_div]
  have n : x ≠ y.swap := fun e => t (by rw [e,Prod.swap_swap])
  simp [link,n,t]

theorem link_budget (b : Budget (fun i => 2*p i) A) :
    Budget (mass p A) (link A) := by
  intro x
  rw [sum_eq_single x.swap]
  · simp only [link,if_true,abs_div,mass]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact le_add_of_nonneg_right (by split_ifs; exact reserve_nonneg b _; exact le_rfl)
  · intro y _ e
    simp [link,e]
  simp

theorem state_diag (p : I → ℝ) (h : Skew A) (x : I × I) :
    state p A x x = mass p A x := by
  simp [state,phaseBlock,skew_diag (link_skew h)]

theorem off (p : I → ℝ) (A : Edge I) (x y : I × I) (d : x ≠ y) (n : y ≠ x.swap) :
    state p A x y = 0 := by simp [state,phaseBlock,d,link,n]

theorem conserve (p : I → ℝ) (A : Edge I) : Conserves (state p A) := by
  intro E x y n
  by_cases d : x=y
  · subst y; rfl
  by_cases t : y=x.swap
  · subst y; exact add_comm _ _
  exact False.elim (n (off p A x y d t))

theorem coupled (h : Skew A) (b : Budget (fun i => 2*p i) A) :
    Coupling p (state p A) := by
  refine ⟨block_positive (link_skew h) (link_budget b),?_,?_⟩
  · intro i k
    by_cases d : i=k
    · subst k
      simp only [state_diag p h,← Complex.ofReal_sum,mass_sum,if_true]
    rw [if_neg d]
    apply sum_eq_zero
    intro j _
    apply off p A _ _ (by simp [d])
    simp only [Prod.swap_prod_mk,ne_eq,Prod.mk.injEq]
    grind
  intro i k
  by_cases d : i=k
  · subst k
    simp only [state_diag p h,fun j => mass_symm p h i j,← Complex.ofReal_sum,
      mass_sum,if_true]
  rw [if_neg d]
  apply sum_eq_zero
  intro j _
  apply off p A _ _ (by simp [d])
  simp only [Prod.swap_prod_mk,ne_eq,Prod.mk.injEq]
  grind

end ClockFlow.Flux.Record
