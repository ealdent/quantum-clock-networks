import Formal.ClockHeightDistance
import Formal.ClockWallIsometry

/-!
A measurement insensitive to the copied bit cannot distinguish the
two preparations in the limit. A pass set of any coherent row probe
with the bond colors held fixed is one such measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Intervention Readout
variable {Y : Type} [Fintype Y]

omit [NeZero n] [NeZero q] [Fact (2 < n)] in
theorem test {A : Type} [Fintype A] (M : Wall.Probe A Y) (u v : A → ℂ)
    (p : weight u = 1) (r : weight v = 1) (c : ℂ) :
    (M.event v - M.event u)^2 ≤ weight (u - c • v) := by
  have b : hit (fun z => ¬ M.accept z) (M.act u) ≤ 1 - M.event u := by
    rw [Wall.Probe.event,projected,projected]
    exact (eq_sub_of_add_eq' ((Readout.total M.accept _).trans ((M.unit u).trans p))).le
  have h := with_loss M.accept ((M.unit v).trans r) le_rfl b c
  rw [M.unit,p,sub_self,zero_add] at h
  rw [← M.unit (u - c • v),map_sub,map_smul]
  exact h

variable (e : (n:ZMod q) ≠ 0) (S : Split n)
include e

theorem indistinguishable (M : Wall.Probe (StateSpace n q) Y)
    (k : (∑ b, M.event (choice S b)) = M.event (trial n q)) :
    ((∑ b, M.event (choice S b)) - M.event (ideal n q))^2 ≤ errorSize n := by
  rw [k]
  exact (test M _ _ (ideal_unit e).1 (trial_unit e).1 (coefficient n)).trans (close e)

theorem snapshot (P : StateSpace n q → Prop) :
    ((∑ b, hit P (choice S b)) - hit P (ideal n q))^2 ≤ errorSize n := by
  refine indistinguishable e S (Wall.basis P) ?_
  change (∑ b, hit P (choice S b)) = hit P (trial n q)
  unfold hit
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : P z
  · simp only [if_pos h]
    exact diagonal S _ _
  simp [h]

theorem before :
    (reading S (trial n q) - signal n)^2 ≤ 64 * errorSize n := by
  obtain ⟨a,h⟩ := ideal_unit e
  have b := (trial_unit e).1
  have k := Bell.continuity (setup S equalAxes) _ _ ((OrderBell.unit _).trans a)
    ((OrderBell.unit _).trans b) (coefficient n)
  rw [attached,exact_score _ e _ h a] at k
  rw [reading,← neg_sub,neg_sq]
  exact k.trans (mul_le_mul_of_nonneg_left (close e) (by norm_num))

variable (K : Wall.Paint n q → Wall.Probe (Rows n) Y)

def readout : Wall.Probe (StateSpace n q) (Wall.Paint n q × Y) where
  act := {
    toFun := fun u z => (K z.1).act (fun x => u (z.1,x)) z.2
    map_add' := by
      intro u v
      funext z
      exact congrFun ((K z.1).act.map_add (fun x => u (z.1,x)) (fun x => v (z.1,x))) z.2
    map_smul' := by
      intro c u
      funext z
      exact congrFun ((K z.1).act.map_smul c (fun x => u (z.1,x))) z.2 }
  unit u := by
    rw [weight,weight,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => (K a).unit (fun x => u (a,x))
  accept z := (K z.1).accept z.2

theorem colored :
    ((∑ b, (readout K).event (choice S b)) - (readout K).event (ideal n q))^2 ≤
      errorSize n := by
  refine indistinguishable e S _ ?_
  have k (b) (z : Wall.Paint n q × Y) :
      (readout K).act (choice S b) z =
        if S.side (Wall.index z.1).1 = b then (readout K).act (trial n q) z else 0 := by
    have d : (fun x => choice S b (z.1,x)) =
        if S.side (Wall.index z.1).1 = b then (fun x => trial n q (z.1,x)) else 0 := by
      funext x
      rw [choice,side_copy]; split <;> rfl
    change (K z.1).act (fun x => choice S b (z.1,x)) z.2 = _
    rw [d]; split
    · rfl
    rw [map_zero]; rfl
  simp only [Wall.Probe.event,hit,k]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  split
  · simp [apply_ite Complex.normSq]
  simp

end ClockNetwork.Layer
