import Formal.ClockLampPathInterior

/-!
The profile and the moving-cutoff descriptions have the same
closed region under successive differences and partial sums.
Every listed cutoff is evaluated on one and the same schedule.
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

theorem region (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
    (H : IsLUB (unrestricted B W a) (1/2+u)) (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d)
    (t : 0 < u) (e : q < u) (n : ℕ) :
    closure {y : Fin n → ℝ | follows B W a z d q y} = {y | amount (step y) ≤ u} := by
  have g : IsClosed {y : Fin n → ℝ | amount (step y) ≤ u} := by
    have r : Continuous (amount (I:=Fin (n+1))) :=
      (continuous_finset_sum _ (fun i _ => (continuous_apply i).abs)).div_const _
    exact isClosed_le (r.comp (continuous_step n)) continuous_const
  refine Set.Subset.antisymm (closure_minimal ?_ g) ?_
  · rintro y ⟨A,i,R,θ,_,_,_,b',_,v,_⟩
    have l := LampPath.necessary B W f s c p H.1 R (ordered b' m).monotone
    rw [show (fun j => LampCut.bias B W R (θ j)) = y from funext v] at l
    exact l
  intro y j
  have k : step y ∈ closure {v | Has B W a (z-room n d) (room n d) q v} := by
    rw [LampProfile.region B W f s c p H h _ (room_nn n m) t e]
    exact ⟨balance y,j⟩
  have u' : {v : Fin (n+1) → ℝ | Has B W a (z-room n d) (room n d) q v} ⊆
      path ⁻¹' closure {y | follows B W a z d q y} :=
    fun _ l => subset_closure (of_profile B W z m l)
  have w := closure_minimal u' (isClosed_closure.preimage (continuous_path n)) k
  exact (show path (step y) = y from accumulate y) ▸
    (show path (step y) ∈ closure {r | follows B W a z d q r} from w)

end ClockNetwork.LampPath
