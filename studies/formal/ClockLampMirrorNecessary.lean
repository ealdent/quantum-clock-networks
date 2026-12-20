import Formal.ClockLampMirrorTask

/-!
Any exact answer with a uniform margin is constant in
the date and invariant under both hidden changes of
convention. Connectedness alone handles the date.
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
variable {P : Task Y} (q : Apart a ε P) (e : 0 < ε) (C : Calibrated α β a)
include q e C

theorem Apart.no_date :
    P α β t f b = P α β u f b := by
  have w : IsLocallyConstant (fun r => P α β r f b) := by
    intro s
    rw [isOpen_iff_mem_nhds]
    intro r k
    refine (close_columns α β a r e).mono (fun y z => ?_)
    change P α β y f b ∈ s
    rw [q C C (z f b)]
    exact k
  exact w.apply_eq_of_preconnectedSpace _ _

theorem Apart.swap :
    P α β t f b = P α β t (!f) (!b) := by
  obtain ⟨_,_,r⟩ := LampMirror.uniform C e
  obtain ⟨v,_,w⟩ := r 0
  exact (q C C (w t f b)).symm.trans (q.no_date e C)

theorem Apart.mirror :
    P (conj α) (conj β) (-t) (!f) b = P α β t f b := by
  apply q (calibrate C) C
  intro j s
  have k := both (α:=α) (β:=β) (t:=t) (a:=a) (f:=f) s
  unfold column delay
  split <;> [rw [k.1];rw [k.2]] <;> simpa using e.le

theorem Apart.reduce :
    P α β t f b = P α β 0 (if b then f else !f) true := by
  cases b
  · exact (q.swap e C).trans (q.no_date e C)
  exact q.no_date e C

end ClockNetwork.LampMirror
