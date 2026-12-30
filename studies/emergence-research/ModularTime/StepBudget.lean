import ModularTime.StepSmall

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

/-- Counts omit the initial single test and the one optional sign test.
The Boolean is true as long as the amplitudes seen so far are all real. -/
inductive Ledger : ℕ → ℕ → ℕ → Bool → Prop where
  | start : Ledger 1 1 0 true
  | before {d y p b c q : ℕ} (l : Ledger d y p true) (le : b≤y)
      (cost : q ≤ 4*(b+c)*b+c^2) (stillReal : Bool) :
      Ledger (d+(b+c)) (b+c) (p+q) stillReal
  | reveal {d y p b c q : ℕ} (l : Ledger d y p true) (le : b≤y)
      (cost : 2*q ≤ 16*(b+c)*b+3*c^2) :
      Ledger (d+(b+c)) (b+c) (p+q) false
  | after {d y p b c q : ℕ} (l : Ledger d y p false) (le : b≤y)
      (cost : 2*q ≤ 12*(b+c)*b+3*c^2) :
      Ledger (d+(b+c)) (b+c) (p+q) false

theorem Ledger.bound {d y p : ℕ} {real : Bool} (h : Ledger d y p real) :
    y ≤ d ∧ 4*p + (if real then 5*y^2 else 0) ≤ 9*d^2 := by
  induction h with
  | start => decide
  | @before d y p b c q _ le cost r ih =>
    constructor
    · omega
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ih.1
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
      cases r <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;>
        nlinarith [ih.2,Nat.zero_le (b*c),Nat.zero_le (b*u),Nat.zero_le (c*u),
          Nat.zero_le (b*v),Nat.zero_le (c*v)]
  | @reveal d y p b c q _ le cost ih =>
    constructor
    · omega
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ih.1
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
      simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at *
      nlinarith [ih.2,Nat.zero_le (b*c),Nat.zero_le (b*u),Nat.zero_le (c*u),
        Nat.zero_le (b*v),Nat.zero_le (c*v)]
  | @after d y p b c q _ le cost ih =>
    constructor
    · omega
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ih.1
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
      simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at *
      nlinarith [ih.2,Nat.zero_le (b*c),Nat.zero_le (b*u),Nat.zero_le (c*u),
        Nat.zero_le (b*v),Nat.zero_le (c*v)]

theorem Ledger.quadratic {d y p : ℕ} {real : Bool} (h : Ledger d y p real) :
    p+2 ≤ 9*d^2/4+2 := by
  have := h.bound.2
  omega

end ModularTime.ReturnSteps

