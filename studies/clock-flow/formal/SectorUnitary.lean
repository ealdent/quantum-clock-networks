import ClockFlow.SectorBalance

/-! A unitary can exchange any two cells with equal fibres.
The equivalence is insensitive to relabeling of the environment. -/
noncomputable section
namespace ClockFlow.Cells
open Finset Matrix
open scoped ComplexConjugate
variable {A B : Type*} [Fintype A] [DecidableEq A]

def Reversible (U : Local A) := Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem unitary_balance {U : Local A} (h : Reversible U) :
    Complete (fun _ : Unit => U) ∧ UnitalPop (fun _ : Unit => U) := by
  constructor
  · intro i j
    have a := congrArg (fun Q : Local A => Q i j) h.1
    simpa [Matrix.mul_apply,Matrix.one_apply] using a
  intro j
  have e := congrArg (fun Q : Local A => Q j j) h.2
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,Matrix.one_apply_eq] at e
  apply Complex.ofReal_injective
  simpa [prob] using e

def perm (e : Equiv.Perm A) : Local A := Matrix.of fun j i => if e i=j then 1 else 0

theorem perm_unitary (e : Equiv.Perm A) : Reversible (perm e) := by
  have p (i j : A) : e j=i ↔ e.symm i=j := by
    rw [Equiv.symm_apply_eq]; exact eq_comm
  constructor
  · apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply,perm,Matrix.one_apply,mul_ite,eq_comm]
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply,perm,p,Matrix.one_apply,mul_ite,eq_comm]

theorem possible_unitary (F : A → B → Prop) (i j : A) :
    (Includes F i j ∧ Includes F j i) ↔
    ∃ U : Local A, Legal F U ∧ Reversible U ∧ U j i = 1 := by
  constructor
  · rintro ⟨a,b⟩
    let e := Equiv.swap i j
    refine ⟨perm e,(legal_iff F _).mpr ?_,perm_unitary _,by simp [perm,e]⟩
    intro x y q
    have t : e y = x := by
      by_contra u; simp [perm,u] at q
    subst x
    by_cases h : y=i
    · subst y; simpa [e] using a
    by_cases g : y=j
    · subst y; simpa [e] using b
    simp [e,Equiv.swap_apply_of_ne_of_ne h g,Includes]
  rintro ⟨U,l,r,h⟩
  have ne : U j i ≠ 0 := by rw [h]; exact one_ne_zero
  obtain ⟨c,s⟩ := unitary_balance r
  exact ⟨(legal_iff F U).mp l j i ne,unital_cut c (fun _ => l) s () ne⟩

def puncture (b₀ : B) (i : Bool) (b : B) := i=true ∨ b≠b₀

theorem one_site (b₀ : B) (K : Local Bool) :
    Legal (puncture b₀) K ↔ K false true = 0 := by
  rw [legal_iff]
  constructor
  · intro h
    by_contra nz
    have g := h false true nz b₀ (Or.inl rfl)
    simp [puncture] at g
  intro e j i v b h
  cases j <;> cases i <;> simp_all [puncture]

end ClockFlow.Cells
