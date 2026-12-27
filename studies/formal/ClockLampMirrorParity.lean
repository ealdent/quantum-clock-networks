import Formal.ClockLampMirrorNecessary

/-!
The remaining invariant bit is the parity of the three
signs relative to a nominated reference phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open LampDirection
variable {μ ν : ℂ} {u ε : ℝ} {f g : Bool}
variable {Y : Type} {b c : Bool}

def parity (α μ : ℂ) (f b : Bool) : Bool :=
  if μ = α then (if b then f else !f) else (if b then !f else f)

def Factors (α : ℂ) (a : ℝ) (P : Task Y) :=
  ∃ r : Bool → Y, ∀ μ ν, Calibrated μ ν a → ∀ t f b,
    P μ ν t f b = r (parity α μ f b)

theorem factor {P : Task Y} (q : Apart a ε P) (e : 0 < ε) (C : Calibrated α β a) :
    Factors α a P := by
  refine ⟨fun j => P α β 0 j true,?_⟩
  intro μ ν p t f b
  rcases options C.toSetting p.toSetting with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [parity,if_pos rfl]
    exact q.reduce e C
  have r := q.mirror (t:=-t) (f:=!f) (b:=b) e C
  rw [neg_neg,Bool.not_not] at r
  rw [r,parity,if_neg (distinct_phase C.toSetting).symm]
  simpa only [Bool.not_not] using (q.reduce (t:=-t) (f:=!f) (b:=b) e C)

theorem signs (o : Setting α β) (f b : Bool) :
    parity α α (!f) b = !parity α α f b ∧
    parity α α f (!b) = !parity α α f b ∧
    parity α (conj α) f b = !parity α α f b := by
  cases f <;> cases b <;> simp [parity,(distinct_phase o).symm]

end ClockNetwork.LampMirror
