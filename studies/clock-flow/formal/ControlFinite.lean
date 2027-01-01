import ClockFlow.ControlRoots

/-! No nontrivial action on a finite set follows from
commutation constraints alone. No continuity is assumed for the action. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V Q : Operator I} {K X : Type*} {D : K → Operator I}

structure Action (D : K → Operator I) (X : Type*) where
  act : Operator I → X → X
  one : ∀ x, act 1 x=x
  mul : ∀ {U V}, allowed D U → allowed D V → ∀ x, act (U*V) x = act U (act V x)

variable {F : Action D X} {S : Set X}
  (h : ∀ V, allowed D V → Set.MapsTo (F.act V) S S)

include h in
def restriction (a : allowed D U) : Equiv.Perm S where
  toFun p := ⟨_,h _ a p.property⟩
  invFun p := ⟨_,h _ a.adj p.property⟩
  left_inv p := by
    apply Subtype.ext
    change F.act Uᴴ (F.act U p.val)=p.val
    rw [← F.mul a.adj a,show Uᴴ*U=1 from (unitary.mem_iff.mp a.1).1,F.one]
  right_inv p := by
    apply Subtype.ext
    change F.act U (F.act Uᴴ p.val)=p.val
    rw [← F.mul a a.adj,show U*Uᴴ=1 from (unitary.mem_iff.mp a.1).2,F.one]

theorem allowed.pow (a : allowed D U) (n : ℕ) : allowed D (U^n) := by
  induction n with
  | zero => rw [pow_zero]; exact idle _
  | succ _ ih => rw [pow_succ]; exact ih.mul a

include h in
theorem restrict_power (a : allowed D U) (n : ℕ) (x : S) :
    F.act (U^n) x.val = ((restriction h a ^ n) x).val := by
  induction n with
  | zero => rw [pow_zero,pow_zero,F.one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',F.mul a (a.pow n),ih,Equiv.Perm.mul_apply]
    rfl

include h in
theorem no_permutation (s : S.Finite) (a : allowed D U) {x : X} (p : x ∈ S) :
    F.act U x=x := by
  classical
  letI := s.fintype
  let n := Fintype.card (Equiv.Perm S)
  obtain ⟨V,b,v⟩ := a.roots n Fintype.card_pos
  have k := restrict_power h b n ⟨x,p⟩
  rw [v,show restriction h b ^ n=1 from pow_card_eq_one] at k
  exact k

end ClockFlow.Conserving
