import Formal.ClockOverlapAlgebra

/-! The observables commuting with the physical tests, classified
even among arbitrary complex matrices on the full supported space. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open MatrixTest Resident
open Resident.Ring (Mask)
variable {n : ℕ}

def space (n : ℕ) : (Mask n × Bool × Mask n × Mask n × Mask n) ≃ Word n where
  toFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩
  invFun x := (x.flags,x.bit,x.field,x.left,x.right)
  left_inv _ := rfl
  right_inv _ := rfl

instance finiteWords : Fintype (Word n) := Fintype.ofEquiv _ (space n)

def Central (R : Fin n → Word n → Word n → Prop) (M : Op (Word n)) :=
  (∀ i d, Commutes M (ask Word.cell i d)) ∧ (∀ i, Commutes M (mix (R i)))

theorem physical (i : Fin n) : Hermitian (mix (One i)) ∧ Hermitian (mix (Two i)) :=
  ⟨mixing_test _ (fun _ _ t j h => (t j h).symm),
    mixing_test _ (fun _ _ t j h k => (t j h k).symm)⟩

theorem general (h : 2 ≤ n) (R : Fin n → Word n → Word n → Prop) (M : Op (Word n)) :
    Central R M ↔ ∃ f, M = diag f ∧ Invariant R f := by
  constructor
  · rintro ⟨a,t⟩
    have d := determined M _ a (fun _ _ _ => same_body h)
    refine ⟨_,d,fun i => (tests _ _).mp ?_⟩
    exact d ▸ t i
  · rintro ⟨f,rfl,t⟩
    exact ⟨reads _ _,fun i => (tests _ _).mpr (t i)⟩

theorem full_one (h : 2 ≤ n) (M : Op (Word n)) :
    Central One M ↔ ∃ d : Bool → Mask n → ℂ, M = diag (fun x => d x.bit x.field) := by
  rw [general h]
  constructor
  · rintro ⟨f,rfl,k⟩
    obtain ⟨d,t⟩ := (single_class h f).mp k
    exact ⟨d,congrArg diag (funext t)⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,rfl,(single_class h _).mpr ⟨d,fun _ => rfl⟩⟩

theorem full_two (h : 3 ≤ n) (M : Op (Word n)) :
    Central Two M ↔ ∃ d : Bool → ℂ, M = diag (fun x => d x.bit) := by
  rw [general (by omega)]
  constructor
  · rintro ⟨f,rfl,k⟩
    obtain ⟨d,t⟩ := (pair_class h f).mp k
    exact ⟨d,congrArg diag (funext t)⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,rfl,(pair_class h _).mpr ⟨d,fun _ => rfl⟩⟩

theorem universal (h : 2 ≤ n) {R : Fin n → Word n → Word n → Prop} {M : Op (Word n)}
    (k : Central R M) (i : Fin n) (A : Op (Word n)) (u : ∀ x y, A x y ≠ 0 → R i x y) :
    Commutes M A := by
  obtain ⟨f,rfl,_⟩ := (general h _ _).mp k
  exact all_interactions f _ (k.2 i) A u

end ClockNetwork.Overlap.Wire
