import Formal.ClockLampPathTradeoff

/-!
One full clock and lamp measurement suffices for both readings.
A cut is a deterministic postprocessing of its output. It cannot
be changed after throwing away the necessary label information.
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

open LampOrder

theorem pooled (R : Rule levels a A) {T : A × ZMod 2 → Operator (X × Fin 28)}
    (g : Reads R F B b (choice P) T) (θ : ℝ) :
    Delivers R B F P b θ (coarse (side R θ) T) := by
  have h := device (side R θ) g.1 g.2.1
  refine ⟨h.1,h.2,fun e u z => ?_⟩
  rw [add_rows]
  have m : (fun i j => mean (T (i,j)) (mark B u)) = R.table b B P u :=
    funext fun i => funext fun j => g.2.2 _ _ z i j
  rw [m]

def useCut (R : Rule levels a A) (T : A × ZMod 2 → Operator (X × Fin 28))
    (early : Bool) (θ : ℝ) :=
  LampCut.decoded early (coarse (side R θ) T) (mark B W.u) (mark B W.v)

theorem read (s : SymmetricOp K) (p : Sharp P) (R : Rule levels a A)
    {T : A × ZMod 2 → Operator (X × Fin 28)} (g : Reads R F B b (choice P) T)
    (early : Bool) (θ : ℝ) :
    useCut B W R T early θ = accuracy B W R early θ :=
  fair B W s p R θ early (pooled B R g θ)

def both (a z d q : ℝ) : Set ℝ :=
  {x | ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (θ τ : ℝ)
      (T : A × ZMod 2 → Operator (X × Fin 28)),
    Fintype.card A ≤ 746 ∧ Function.Injective R.time ∧
    θ+2*d < τ ∧ Margin R θ z d ∧ Margin R τ z d ∧
    Reads R F B b (choice P) T ∧ 1/2+q < LampCut.optimum B W R ∧
    x = min (useCut B W R T true θ) (useCut B W R T false τ)}

end ClockNetwork.LampPath
