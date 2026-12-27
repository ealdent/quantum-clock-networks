import Formal.ClockOffsetTop

/-!
On any ready slice, a source projection can charge at
most the full mass. The upper limit is attained when
every exposed source vector is perpendicular to its pin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (i : Bool) (φ : Source d) (u : Space d X → ℂ)

def available (v : Section d X) (i : Bool) :=
  ∑ l, if ready i l then weight (v l) else 0

theorem ready_all :
    localCost i 1 u = ∑ p, available (row u p) i := by
  simp only [localCost,Module.End.one_apply,available]
  rw [sum_comm (f:=fun p l => if ready i l then weight (row u p l) else 0)]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : ready i l
  · simp only [if_pos h,weight,port,row,Fintype.sum_prod_type (f:=fun p : Choice d =>
      ∑ k, Complex.normSq (u (p,l,k)))]
    cases i
    · simp only [arrange,Bool.false_eq_true,if_false]
      exact sum_congr rfl fun _ _ => sum_comm
    simp only [arrange,if_true]
    rw [sum_comm (f:=fun x y => ∑ k, Complex.normSq (u ((x,y),l,k)))]
    exact sum_congr rfl fun _ _ => sum_comm
  simp [h]

theorem source_bound (h : weight φ = 1) :
    localCost i (pin φ) u ≤ ∑ p, available (row u p) i := by
  rw [← ready_all,localCost,localCost]
  refine sum_le_sum fun l _ => ?_
  split
  · refine sum_le_sum fun y _ => sum_le_sum fun k _ => ?_
    rw [Module.End.one_apply,pin,LinearMap.sub_apply,Module.End.one_apply,outer_apply]
    change weight (removed φ _) ≤ _
    rw [removed_mass φ _ h]
    exact sub_le_self _ (Complex.normSq_nonneg _)
  exact le_rfl

theorem source_full (h : ∀ l, ready i l → ∀ y k, dot φ (port u i l y k) = 0) :
    localCost i (pin φ) u = ∑ p, available (row u p) i := by
  rw [← ready_all,localCost,localCost]
  refine sum_congr rfl fun l _ => ?_
  split
  next r =>
    refine sum_congr rfl fun y _ => sum_congr rfl fun k _ => ?_
    rw [pin,LinearMap.sub_apply,outer_apply,h _ r y k,zero_smul,sub_zero]
  rfl

end ClockNetwork.Offset
