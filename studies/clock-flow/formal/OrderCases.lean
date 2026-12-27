import ClockFlow.OrderUniform

/-! The two ordering decisions are independent even with sharp
classical records and identical setting-by-setting output probabilities. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
open Answer
variable {X Y R H : Operator I}

open Snapshot

theorem bits_first (x y : Bool) : blind (bits x y) ↔ x=false := by
  constructor
  · intro h
    cases x
    · rfl
    have v := congrArg (fun M : Operator Two => M (false,false) (false,false))
      (h false false false true)
    simp [gram,bits,readout_adj,readout_square] at v
    simp [readout,address,relabel] at v
  rintro rfl
  intro s a t t'
  rfl

theorem bits_second (x y : Bool) : blind (swapped (bits x y)) ↔ y=false := by
  constructor
  · intro h
    cases y
    · rfl
    have v := congrArg (fun M : Operator Two => M (false,false) (false,false))
      (h false false false true)
    simp [gram,bits_swapped,readout_adj,readout_square] at v
    simp [readout,relabel] at v
  rintro rfl
  intro t b s s'
  rfl

theorem four_cases (x y q p : Bool) (e : D → Two → ℂ)
    (h : ∀ i, (diagonal (e i)).IsHermitian) :
    (possible q p (fun i => diagonal (e i)) (bits x y) ↔ x=false) ∧
    (possible p q (fun i => diagonal (e i)) (swapped (bits x y)) ↔ y=false) := by
  have k := bits_full x y
  have c := bits_conserve x y e
  rw [candidate k h c,candidate (swapped_full k) h (swapped_conserving c),
    bits_first,bits_second]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem reference_cases (x y : Bool) :
    (independent (bits x y) ↔ x=false) ∧ (independent (swapped (bits x y)) ↔ y=false) :=
  ⟨observable.trans (bits_first x y),observable.trans (bits_second x y)⟩

end ClockFlow.Order
