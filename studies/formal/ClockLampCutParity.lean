import Formal.ClockLampCutReader

/-!
The fixed four-outcome decision rule guesses the first input
exactly when the chronological and lamp bits have the prescribed
parity. Its usual fair-prior success is the computed accuracy.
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

def predict (early : Bool) (i : Bool × ZMod 2) : ℝ :=
  if i.2 = flag (action early i.1) then 1 else 0

theorem allowed (early : Bool) : admissible (predict early) := by
  intro i
  unfold predict
  split <;> simp

theorem guesses (early : Bool) (p : Results Bool) :
    ∑ i, LampDecision.joint p i * predict early i = hit p (action early) := by
  rw [Fintype.sum_prod_type]
  simp [LampDecision.joint,predict,hit]

theorem parity (early : Bool) (p n : Results Bool) (h : ∑ i, LampDecision.joint n i = 1) :
    LampDecision.score (LampDecision.joint p) (LampDecision.joint n) (predict early) =
    rate p n (action early) := by
  rw [LampDecision.score,rate]
  simp only [mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,h,guesses]
  ring

def decoded (early : Bool) (T : Bool × ZMod 2 → Operator X) (u v : X → ℂ) :=
  LampDecision.score (fun i => mean (T i) u) (fun i => mean (T i) v) (predict early)

theorem fair (s : SymmetricOp K) (p : Sharp P) (R : Rule levels a A) (θ : ℝ)
    (early : Bool) {T : Bool × ZMod 2 → Operator (X × Fin 28)} (q : Delivers R B F P b θ T) :
    LampCut.decoded early T (mark B W.u) (mark B W.v) = accuracy B W R early θ := by
  have h : ∑ i, LampDecision.joint (record T (mark B W.v)) i = 1 := by
    rw [q.2.2 _ _ W.second]
    refine LampDecision.law ?_ (pooled _ (R.row b B s p W.two))
    rw [← R.total]
    unfold merge
    rw [← sum_fiberwise univ (side R θ) R.prob]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp
  exact (parity early (record T (mark B W.u)) _ h).trans (operational B W R θ early q)

end ClockNetwork.LampCut
