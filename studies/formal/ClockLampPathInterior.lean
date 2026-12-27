import Formal.ClockLampPathTrace

/-!
An interior list of desired biases can be reproduced exactly
by a single clock with genuine real cutoffs, with arbitrary gaps,
and with high full-label accuracy on the same schedule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}
open Stationary
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable {u q : ℝ}

theorem of_profile (z : ℝ) (m : 0 ≤ d) {v : Fin (n+1) → ℝ}
    (l : Has B W a (z-room n d) (room n d) q v) :
    follows B W a z d q (path v) := by
  obtain ⟨A,i,R,g,k,o,r,rfl,t⟩ := l
  obtain ⟨θ,b',s,h⟩ := place R g r m
  refine ⟨A,i,R,θ,k,o,fun j => ?_,b',s,fun j => ?_,t⟩
  · exact (r.1 j).trans_le (sub_le_self _ (room_nn n m))
  exact (congrFun (graph B W R h) j).symm

theorem interior (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
    (H : IsLUB (unrestricted B W a) (1/2+u)) (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d)
    {y : Fin n → ℝ} (l : amount (step y) < u) (e : q < u) :
    follows B W a z d q y := by
  have j := LampProfile.interior B W f s c p H h (z-room n d) (room_nn n m) (balance y) l e
  simpa only [accumulate] using of_profile B W z m j

theorem continuous_path (n : ℕ) : Continuous (path (n:=n)) := by
  refine continuous_pi fun j => continuous_finset_sum _ (fun i _ => ?_)
  by_cases k : i < j.succ
  · simpa only [if_pos k] using (continuous_apply i : Continuous (fun x : Fin (n+1) → ℝ => x i))
  simp only [if_neg k]
  exact continuous_const

theorem continuous_step (n : ℕ) : Continuous (step (n:=n)) := by
  refine continuous_pi fun j => Continuous.sub ?_ ?_
  · cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_const
    | cast i => simp only [Fin.snoc_castSucc]; exact continuous_apply _
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact continuous_const
  | succ i => simp only [Fin.cons_succ]; exact continuous_apply _

end ClockNetwork.LampPath
