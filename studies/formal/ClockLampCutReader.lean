import Formal.ClockLampCutPool

/-!
The earlier-versus-later flag is the only time information
delivered to the decision rule. Each of the two inputs induces
the pooled distribution, including every clock label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}
open Stationary Reservoir
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)

def side (R : Rule levels a A) (θ : ℝ) (k : A) : Bool := decide (R.time k < θ)

def action (early side : Bool) := if side then early else !early

theorem grouped_hit (R : Rule levels a A) (θ : ℝ) (early : Bool) (p : Results A) :
    hit (pool (side R θ) p) (action early) = hit p (group R early θ) := by
  rw [hit,hit,← sum_fiberwise univ (side R θ) (fun i => p i (flag (group R early θ i)))]
  refine sum_congr rfl fun k _ => ?_
  unfold pool merge
  refine sum_congr ?_ fun i l => ?_
  · ext i
    simp
  have f : action early k = group R early θ i := by
    rw [← (mem_filter.mp l).2]
    simp only [side,action,decide_eq_true_eq,group,policy]
  rw [f]

def Delivers (R : Rule levels a A) (B : Bands K levels) (F P : Operator X) (b θ : ℝ)
    (T : Bool × ZMod 2 → Operator (X × Fin 28)) :=
  POVM T ∧ (∀ i, Commute (Stationary.joint F K levels a) (T i)) ∧
  ∀ e u, Eigen F e u → record T (mark B u) = pool (side R θ) (R.table b B P u)

theorem reader (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
    (R : Rule levels a A) (θ : ℝ) (b : ℝ) :
    ∃ T, Delivers R B F P b θ T := by
  obtain ⟨T,t,l,w⟩ := R.sample_joint b B f s c (binary p)
  have h := device (side R θ) t l
  refine ⟨_,h.1,h.2,fun e u z => ?_⟩
  rw [add_rows]
  have m : (fun i j => mean (T (i,j)) (mark B u)) = R.table b B P u :=
    funext fun i => funext fun j => w _ _ z i j
  rw [m]

theorem operational (R : Rule levels a A) (θ : ℝ) (early : Bool)
    {T : Bool × ZMod 2 → Operator (X × Fin 28)} (q : Delivers R B F P b θ T) :
    rate (record T (mark B W.u)) (record T (mark B W.v)) (action early) =
      accuracy B W R early θ := by
  rw [q.2.2 _ _ W.first,q.2.2 _ _ W.second,rate,grouped_hit,grouped_hit]
  rfl

end ClockNetwork.LampCut
