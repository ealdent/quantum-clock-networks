import Formal.ClockOffsetProductBound

/-!
At the initial word both local sources act. Their two
penalties control deviations from the product settings.
Together with the initial device test, they bound the
distance to the correct initial ray on the full space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (φ ψ : Source d) (u : Space d X → ℂ)
def frame (u : Space d X → ℂ) (l : Flags) (z : Choice d × Device d X) := u (z.1,l,z.2)
def anchor := prod (inputs φ ψ) (initialState A B)
def rootLoss := ∑ p, weight (residual A B p (row u p) .initial)

theorem anchor_unit (h : weight φ = 1) (k : weight ψ = 1) :
    weight (anchor A B φ ψ) = 1 := by
  rw [anchor,prod_mass,inputs_weight,h,k,initialState,signal_unit];norm_num

theorem local_at_start (i : Bool) (M : Operator (ZMod d)) :
    (∑ y, ∑ k, weight (M (port u i start y k))) ≤ localCost i M u := by
  have h : ready i start := by cases i <;> rfl
  simp only [localCost]
  let q (l : Flags) := if ready i l then ∑ y, ∑ k, weight (M (port u i l y k)) else 0
  have nn (l) : 0 ≤ q l := by
    unfold q;split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nn _
    exact le_rfl
  have g := single_le_sum (f:=q) (fun l _ => nn l) (mem_univ start)
  simpa only [q,if_pos h] using g

variable (h : weight φ = 1) (k : weight ψ = 1)
include h k

theorem input_bound :
    failA (inputs φ ψ) (frame u start) ≤
      localCost true (pin φ) u + localCost false (pin ψ) u := by
  refine le_trans ?_ (add_le_add (local_at_start u true (pin φ)) (local_at_start u false (pin ψ)))
  conv_rhs => lhs; rw [sum_comm]
  rw [sum_comm (f:=fun y r => weight (pin ψ (port u false start y r))),
    ← sum_add_distrib]
  exact sum_le_sum fun r _ => union_bound φ ψ (fun z => u (z,start,r)) h k

theorem root_bound :
    weight (removed (anchor A B φ ψ) (frame u start)) ≤
      rootLoss A B u + localCost true (pin φ) u + localCost false (pin ψ) u := by
  have a : weight (inputs φ ψ) = 1 := by rw [inputs_weight,h,k,mul_one]
  have b : weight (initialState A B) = 1 := signal_unit ..
  have r := union_bound (inputs φ ψ) (initialState A B) (frame u start) a b
  rw [add_assoc,add_comm (rootLoss ..)]
  exact r.trans (add_le_add (input_bound φ ψ u h k) le_rfl)

end ClockNetwork.Offset
