import Formal.ClockBand48Short

/-!
If the sign detector stays silent, use an independent fair bit. Express this as a legal lottery over two binary effects, on every input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Band48
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate
variable {a b c x u v : ℝ} {d r D : ℕ} {k l : Fin r} {z : ℂ}
open QuadraticLadder (radius Freq H bound)
open Horizon (angle margin report detect)
variable {t δ : ℝ}


variable {Z : Type} [Fintype Z] {V : Bool → Operator (Z × Z)}
variable {ρ : Mat Z} {F : Z → ℝ} {s : ℝ}

def ticket {A : Type} (U : Bool → Operator A) (f : Bool) :=
  if f then 1-U false else U true

theorem valid (a : Reservoir.POVM (Abstain.record V)) :
    ∀ f, Effect (ticket V f) := by
  rintro (_|_)
  · exact a.1 (some true)
  exact Abstain.complement (a.1 (some false))

theorem assigned (h : State ρ) (U : Bool → Operator (Z × Z)) (f : Bool) :
    let Q := Abstain.answer U F ρ t s
    ExchangeRead.chance (fun _ => 1/2) (ticket U) F ρ (fun _ => t) (fun _ => s) f =
      (1 + Q f f - Q (!f) f)/2 := by
  have w := ExchangeRead.prepared h F t s f
  cases f <;> simp only [ExchangeRead.chance,Fintype.sum_bool,ticket,
    ExchangeRead.win,if_true,Bool.false_eq_true,if_false,Epoch.other w,
    Abstain.answer,Bool.not_false,Bool.not_true] <;> ring

theorem conserved {U : Bool → Operator Z} {G : Z → ℝ}
    (k : ∀ o, Commute (Epoch.law G) (mat (Abstain.record U o))) (f : Bool) :
    Commute (Epoch.law G) (mat (ticket U f)) := by
  cases f
  · exact k (some true)
  change Commute _ (mat (1-U false))
  rw [mat,map_sub,LinearMap.toMatrix'_one]
  exact (Commute.one_right _).sub_right (k (some false))

end ClockNetwork.Band48
