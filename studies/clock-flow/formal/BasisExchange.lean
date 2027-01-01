import ClockFlow.BasisLinks

/-! A positive test has a simple witness. Exchange the two
basis rays and leave the other coordinates alone. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

def swap (i j : I) : Operator I :=
  Matrix.of fun a b => if Equiv.swap i j a=b then 1 else 0

omit [Fintype I] in
theorem swap_adj (i j : I) : (swap i j)ᴴ=swap i j := by
  ext a b : 1
  have h : Equiv.swap i j b = a ↔ Equiv.swap i j a = b := by
    constructor <;> rintro rfl <;> simp
  simp [swap,h]

theorem swap_unit (i j : I) : swap i j ∈ unitary (Operator I) := by
  have s : swap i j * swap i j = 1 := by
    ext a b : 1
    rw [Matrix.mul_apply,Finset.sum_eq_single (Equiv.swap i j a)]
    · simp [swap,one_apply]
    · intro t _ n
      simp [swap,Ne.symm n]
    simp
  exact unitary.mem_iff.mpr (by
    change (swap i j)ᴴ*swap i j=1 ∧ swap i j*(swap i j)ᴴ=1
    rw [swap_adj,s]; exact ⟨rfl,rfl⟩)

theorem swap_allowed (d : distinguishes D) (w : permitted D e i j) :
    allowed (charges e) (swap i j) ∧ selectable D (channel (swap i j)) := by
  letI : Nonempty I := ⟨i⟩
  refine option_iff.mpr ⟨swap_unit _ _,(graph_test d).mpr ?_⟩
  intro a b h
  have q : Equiv.swap i j a=b := by
    by_contra n; exact h (by simp [swap,n])
  subst b
  by_cases x : a=i
  · subst a
    rw [Equiv.swap_apply_left]
    exact w
  by_cases y : a=j
  · subst a
    rw [Equiv.swap_apply_right]
    exact w.symm
  rw [Equiv.swap_apply_of_ne_of_ne x y]
  exact .refl _ _ _

theorem exact_swap (d : distinguishes D) :
    permitted D e i j ↔ ∃ U, allowed (charges e) U ∧ selectable D (channel U) ∧
      (∀ k, U k j=if k=i then 1 else 0) := by
  letI : Nonempty I := ⟨i⟩
  constructor
  · intro h
    obtain ⟨a,b⟩ := swap_allowed d h
    refine ⟨_,a,b,fun k => ?_⟩
    have p : Equiv.swap i j k=j ↔ k=i := by
      have h : Equiv.swap i j k=Equiv.swap i j i ↔ k=i := (Equiv.swap i j).injective.eq_iff
      rwa [Equiv.swap_apply_left] at h
    simp [swap,p]
  rintro ⟨_,a,b,f⟩
  exact necessary (option_iff.mp ⟨a,b⟩).2 (by rw [f i,if_pos rfl]; exact one_ne_zero)

end ClockFlow.Conserving
