import Formal.ClockInterveneShift

/-! Finite quantum response on the entire system, including any bypass. All answers are included, and any set of answers is a legitimate binary test. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {O : Type}

theorem null_pos : Positive (0 : Table A) := by
  exact ⟨Empty,inferInstance,fun _ _ => 0,by simp⟩

theorem add_all (T : Finset O) {f : O → Table A} (s : ∀ i, Positive (f i)) :
    Positive (∑ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => simpa using (null_pos (A := A))
  | @insert i t h g =>
    rw [sum_insert h]
    exact plus_pos (s i) g

structure Detector (A O : Type) [Fintype O] where
  E : O → Table A
  pos : ∀ v, Positive (E v)
  full : ∑ v, E v = diagOne

namespace Detector
variable [Fintype O] (D : Detector A O)

def event (T : Finset O) := ∑ v ∈ T, D.E v

theorem binary (T : Finset O) : Binary (D.event T) := by
  refine ⟨add_all T D.pos,?_⟩
  rw [← D.full,event,← sum_sdiff (subset_univ T),add_sub_cancel_right]
  exact add_all _ D.pos

variable [Fintype A]

def output (ρ : Table A) (v : O) := (weight ρ (D.E v)).re

theorem coarse (ρ : Table A) (T : Finset O) :
    ∑ v ∈ T, D.output ρ v = (weight ρ (D.event T)).re := by
  induction T using Finset.induction_on with
  | empty => simp [event,weight]
  | @insert i t h g =>
    rw [sum_insert h,event,sum_insert h,Pulse.split_weight,add_re,g]
    rfl

theorem valid {ρ : Table A} (s : State ρ) : Prob (D.output ρ) := by
  refine ⟨fun v => positive_trace s (D.pos v),?_⟩
  have e : weight ρ diagOne = 1 := by simpa [weight,diagOne,total] using s.one
  rw [D.coarse,event,D.full,e,one_re]

def accepted {I L : Type} (key : I → L) (model : I → O → ℝ) (i : I) :=
  D.event (univ.filter (wins key model i))

theorem one_hit {I L : Type} (key : I → L) (model : I → O → ℝ)
    (r : I → Table A) (i : I) :
    hit key model (fun q => D.output (r q)) i = (weight (r i) (D.accepted key model i)).re := by
  rw [hit,← sum_filter,D.coarse]
  rfl

theorem top {I L : Type} (key : I → L) (model : I → O → ℝ)
    {r : I → Table A} (s : ∀ i, State (r i)) (i : I) :
    hit key model (fun q => D.output (r q)) i ≤ 1 := by
  rw [← (D.valid (s i)).total,hit]
  refine sum_le_sum fun v _ => ?_
  split
  · exact le_rfl
  exact (D.valid (s i)).pos _
end Detector
end Decision

end ClockNetwork.Intervene.Visibility
