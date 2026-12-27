import Formal.ClockLampMirrorParity

/-!
A decoder for two known inputs already reads the
invariant bit. Relabeling the inputs is arbitrarily
close to a reversal with another origin.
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

def Fits (x : Fin 14 → ℝ) (α β : ℂ) (a h t : ℝ) (f b : Bool) (ε : ℝ) :=
  ∀ i : Fin 14, |x i - observed α β a h t f b i.val| ≤ ε

theorem match_record (C : Calibrated α β a) (e : 0 < ε) {x : Fin 14 → ℝ}
    (l : Fits x α β a h t f b (ε/2)) :
    ∃ u, Close x α β a h u (if b then f else !f) ε := by
  cases b
  · obtain ⟨v,w⟩ := imitate (h:=h) C (half_pos e)
    refine ⟨v-t,fun i => ?_⟩
    have m := l i
    have r := w t f false i.val
    simp only [Bool.not_false,observed,if_true] at r
    have p := abs_le.mp m
    have q := abs_le.mp r
    simp only [observed,if_false,Bool.false_eq_true] at p q ⊢
    rw [abs_le]
    constructor <;> linarith
  exact ⟨t,fun i => (show |x i-record α β a h t f i.val| ≤ ε/2 from l i).trans
    (half_le_self e.le)⟩

theorem project (C : Calibrated α β a) (D : Calibrated μ ν a)
    (e : 0 < ε) {x : Fin 14 → ℝ} (l : Fits x μ ν a h t f b (ε/2)) :
    ∃ u, Close x α β a h u (parity α μ f b) ε := by
  rcases options C.toSetting D.toSetting with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [parity,if_pos rfl]
    exact match_record C e l
  have m : Fits x α β a h (-t) (!f) b (ε/2) := by
    intro i
    have y := l i
    unfold observed at y ⊢
    have r := LampMirror.reverse (α:=α) (β:=β) (a:=a) (t:=-t) (f:=!f) (h:=h)
    rw [neg_neg,Bool.not_not] at r
    rw [r] at y
    exact y
  rw [parity,if_neg (distinct_phase C.toSetting).symm]
  simpa only [Bool.not_not] using match_record C e m

end ClockNetwork.LampMirror
