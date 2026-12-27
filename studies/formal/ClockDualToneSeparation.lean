import Formal.ClockDualTonePair

/-!
For a fixed ratio and calibration, the smallest possible
distance between the forward and reverse probability curves
is the sine of the minimum angular error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}

def Minimum (r β δ : ℝ) := (∀ x, δ ≤ miss r β x) ∧ ∃ x, miss r β x = δ

theorem rational (h : p.Coprime q) (d : 0 < q) (β : ℝ) :
    Minimum ((p:ℝ)/q) β (radius p q β) :=
  ⟨fun x => lower x β p d,attain β h d⟩

theorem Minimum.range (a : Minimum r β δ) : δ ∈ Set.Icc 0 (π/2) := by
  obtain ⟨x,b⟩ := a.2
  exact b ▸ miss_range r β x

theorem Minimum.separation (a : Minimum r β δ) (d : 0 < r) :
    (∀ t u, ∃ j s, sin δ ≤ |data r β t true j s - data r β u false j s|) ∧
      ∃ t u, ∀ j s, |data r β t true j s - data r β u false j s| ≤ sin δ := by
  constructor
  · intro t u
    obtain ⟨j,s,l⟩ := peak d β t u
    exact ⟨j,s,l.ge.trans' (increasing a.range (miss_range ..) (a.1 _))⟩
  obtain ⟨x,l⟩ := a.2
  refine ⟨x,x,fun j s => (cap r β x x s j).trans_eq ?_⟩
  rw [add_self_div_two,l]

def fits (x y : Table Bool) (ε : ℝ) := ∀ j s, |x j s-y j s| ≤ ε

def Robust (r β ε : ℝ) :=
  ∃ D : Table Bool → Bool, ∀ t f x, Valid x → fits x (data r β t f) ε → D x = f

theorem halfway (x y : Table Bool) (a : Valid x) (b : Valid y)
    (g : ∀ j s, |x j s - y j s| ≤ 2*ε) :
    ∃ z, Valid z ∧ fits z x ε ∧ fits z y ε := by
  refine ⟨fun j s => (x j s+y j s)/2,fun j s => ?_,fun j s => ?_,fun j s => ?_⟩
  · exact ⟨by linarith [(a j s).1,(b j s).1],by linarith [(a j s).2,(b j s).2]⟩
  all_goals
    obtain ⟨l,u⟩ := abs_le.mp (g j s)
    apply abs_le.mpr
    constructor <;> linarith

end ClockNetwork.DualTone
