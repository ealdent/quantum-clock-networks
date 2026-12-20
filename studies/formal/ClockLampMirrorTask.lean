import Formal.ClockLampMirrorContinuity

/-!
Compare uniform recovery from the full pair of response
curves with recovery from 14 contrasts. No topology,
linearity or regularity is imposed on a decoder.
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

abbrev Task (Y : Type) := ℂ → ℂ → ℝ → Bool → Bool → Y

def Apart (a ε : ℝ) (P : Task Y) :=
  ∀ {α β μ ν t u f g b c}, Calibrated α β a → Calibrated μ ν a →
    (∀ j s, |column α β a t f b j s - column μ ν a u g c j s| ≤ ε) →
    P α β t f b = P μ ν u g c

def Whole (a : ℝ) (P : Task Y) :=
  ∃ (D : (Bool → ℝ → ℝ) → Y) (ε : ℝ), 0 < ε ∧
    ∀ α β, Calibrated α β a → ∀ t f b x,
    (∀ j s, |x j s - column α β a t f b j s| ≤ ε) → D x = P α β t f b

def Fourteen (a h : ℝ) (P : Task Y) :=
  ∃ (D : (Fin 14 → ℝ) → Y) (ε : ℝ), 0 < ε ∧
    ∀ α β, Calibrated α β a → ∀ t f b x,
    (∀ i : Fin 14, |x i - observed α β a h t f b i.val| ≤ ε) → D x = P α β t f b

variable {P : Task Y}

theorem Whole.apart (w : Whole a P) : ∃ ε, 0 < ε ∧ Apart a ε P := by
  obtain ⟨D,r,v,d⟩ := w
  refine ⟨r,v,?_⟩
  intro α β μ ν t u f g b c C M e
  have p := d α β C t f b (column α β a t f b) (fun _ _ => by
    rw [sub_self,abs_zero]; exact v.le)
  exact p.symm.trans (d _ _ M u g c _ e)

theorem Fourteen.whole (w : Fourteen a h P) : Whole a P := by
  obtain ⟨D,r,v,d⟩ := w
  refine ⟨fun x => D (fun i => x true (i.val*h)-x false (i.val*h)),r/2,half_pos v,?_⟩
  intro α β p t f b x e
  apply d _ _ p
  intro i
  rw [columns,abs_le]
  have m := abs_le.mp (e true (i.val*h))
  have n := abs_le.mp (e false (i.val*h))
  constructor <;> linarith

end ClockNetwork.LampMirror
