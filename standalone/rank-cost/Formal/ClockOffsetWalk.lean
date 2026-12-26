import Formal.ClockOffsetEdge

/-!
Compare all nine checks in each sector with a
five-vertex walk pinned at the start. The other three
sectors each have unit potential.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Rule
theorem rules_sum (f : Rule → ℝ) : ∑ a, f a =
    f initial + f aFirst + f bFirst + f aSecond + f bSecond + f compare +
    f early + f missingA + f missingB := by
  rw [show (univ : Finset Rule) =
    {Rule.initial,aFirst,bFirst,aSecond,bSecond,Rule.compare,early,missingA,missingB} by decide]
  simp
  abel

variable (A B : Family (ZMod d) X) (p : Choice d) (u : Section d X)
def rowCost := ∑ a, weight (residual A B p u a)

theorem walk (q : Profile) : q.level * (∑ l, weight (u l)) ≤
    weight (u start) + rowCost A B p u - weight (residual A B p u .initial) := by
  have h₁ := edge _ (first_norm A p.1) (u start) (u onlyA) q.root_pos q.side_pos
  have h₂ := edge _ (second_norm B p.2) (u start) (u onlyB) q.root_pos q.side_pos
  have h₃ := edge _ (first_norm A p.1) (u onlyB) (u both) q.side_pos q.join_pos
  have h₄ := edge _ (second_norm B p.2) (u onlyA) (u both) q.side_pos q.join_pos
  have h₅ := edge _ (write_norm (offsets A B)) (u both) (u stored) q.join_pos q.end_pos
  have f (l) := mul_le_mul_of_nonneg_right q.below.le (weight_nn (u l))
  rw [flags_sum,rowCost,rules_sum]
  simp only [residual]
  linarith only [h₁,h₂,h₃,h₄,h₅,f (false,false,true),f (false,true,true),f (true,false,true),
    congrArg (· * weight (u start)) q.root_id,congrArg (· * weight (u onlyA)) q.side_id,
    congrArg (· * weight (u onlyB)) q.side_id,congrArg (· * weight (u both)) q.join_id,
    congrArg (· * weight (u stored)) q.end_id]

end ClockNetwork.Offset
