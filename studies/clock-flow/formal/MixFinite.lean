import ClockFlow.MixCover

/-! The observables with only finitely many possible orientations
are precisely functions of the recovered reading. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
open RelativeCode
variable {C : Kit I} {i j : I} {A U : Local I}

def display (C : Kit I) (f : Reading C → ℂ) := diagonal (fun i => f (label C i))

theorem display_shift (h : Made C U) (f : Reading C → ℂ) :
    U * display C f * Uᴴ = display C (f ∘ (permute h).symm) := by
  have a : U * display C f = display C (f ∘ (permute h).symm) * U := by
    ext i j : 1
    rw [display,display,mul_diagonal,diagonal_mul]
    by_cases e : U i j=0
    · rw [e,mul_zero,zero_mul]
    have q : permute h (label C j) = label C i := predict h e
    rw [← q,Function.comp_apply,Equiv.symm_apply_apply,mul_comm]
  rw [a,Matrix.mul_assoc,h.unit.2,Matrix.mul_one]

variable {S : Type*} [Fintype S] {M : S → Local I} {ε : ℝ}

theorem covered.approx (h : covered C A M ε) (p : 0 ≤ ε) :
    ∃ f : Reading C → ℂ, ∀ i j, ‖A i j - display C f i j‖ ≤ 2*(Fintype.card S*ε) := by
  choose k d using every C
  refine ⟨fun x => A (k x) (k x),fun i j => ?_⟩
  by_cases u : i=j
  · subst j
    rw [display,diagonal_apply_eq]
    by_cases e : i=k (label C i)
    · rw [← e,sub_self,norm_zero]
      positivity
    exact h.close e (same.mp (d _).symm)
  rw [display,diagonal_apply_ne _ u,sub_zero]
  exact (h.small u).trans (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity))

def finite_orientations (C : Kit I) (A : Local I) :=
  {B | ∃ U, Made C U ∧ U*A*Uᴴ=B}.Finite

theorem exact_menu :
    finite_orientations C A ↔ ∃ f, A=display C f := by
  classical
  constructor
  · intro h
    let D := {B | ∃ U, Made C U ∧ U*A*Uᴴ=B}
    letI : Fintype D := Set.Finite.fintype h
    have a : covered C A (fun s : D => s.1) 0 :=
      fun U u => ⟨⟨_,U,u,rfl⟩,fun _ _ => by simp⟩
    obtain ⟨f,v⟩ := a.approx le_rfl
    refine ⟨f,?_⟩
    ext i j : 1
    simpa [sub_eq_zero] using v i j
  rintro ⟨f,rfl⟩
  letI : Finite (Reading C) := Finite.of_surjective _ (every C)
  apply (Set.finite_range (fun g : Reading C → Reading C => display C (f ∘ g))).subset
  rintro _ ⟨U,h,rfl⟩
  exact ⟨_,(display_shift h f).symm⟩

end ClockFlow.Mixing
