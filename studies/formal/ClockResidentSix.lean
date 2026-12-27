import Formal.ClockResidentOptimum
import Formal.ClockResidentReceipt

/-! The three questions use only flags. A correct neighbouring pattern
is weaker than a correct copy of a full earlier notebook. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ}

def current : Task n := fun a b => decide (a.val = b.val)
def near : Task n := fun a b => decide (Cell.One a.val b.val)
def poorer : Task n := fun a b => near a b && decide (depth b.val < depth a.val)

set_option maxHeartbeats 1200000 in
theorem six_here : optimum (current (n := 6)) = 364 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem six_near : optimum (near (n := 6)) = 449 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem six_poorer : optimum (poorer (n := 6)) = 364 := by decide +kernel

theorem genuine [NeZero n] (h : 2 ≤ n) (a b : Legal n) :
    poorer a b = true ↔ Cover b.val a.val := by
  rw [lower h a.property b.property,poorer,near,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,v⟩,lt⟩
    have on := (Parity.active h i a).mp (v ▸ b.property)
    have d : a.val i = true := by
      cases z : a.val i
      · rw [v,plus_one z] at lt
        omega
      · rfl
    exact ⟨i,(Ring.compare _ _).1.mpr ⟨on,d⟩,by rwa [link,if_pos on]⟩
  · rintro ⟨i,l,e⟩
    have on := ((Ring.compare _ _).1.mp l).1
    have k := (rank_contact _ _).2.mp l
    rw [e]
    exact ⟨⟨i,by rw [link,if_pos on]⟩,by omega⟩

end ClockNetwork.Resident.Ring.Label
