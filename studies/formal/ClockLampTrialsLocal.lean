import Formal.ClockLampTrialsStopping

/-!
Pointwise performance strictly above one half forces
local constancy of the desired answer. The local radius
may depend on the true parameters.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}
variable {t u : ℝ} {f b : Bool} (w : Better a P) (C : Calibrated α β a)
include w C

theorem Better.local_answer (t : ℝ) (f b : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ ν, Calibrated μ ν a → ∀ u g c,
      (∀ j s, |column μ ν a u g c j s - column α β a t f b j s| ≤ ε) →
      P μ ν u g c = P α β t f b := by
  obtain ⟨D,H⟩ := w
  obtain ⟨e,h,l⟩ := D.persists (valid C t f b) (H _ _ C t f b)
  refine ⟨e,h,?_⟩
  intro μ ν p u g c r
  exact D.unique (valid p u g c) (H _ _ p u g c) (l _ (valid p u g c) r)

theorem Better.no_date : P α β t f b = P α β u f b := by
  have j : IsLocallyConstant (fun r => P α β r f b) := by
    intro s
    rw [isOpen_iff_mem_nhds]
    intro r k
    obtain ⟨_,e,m⟩ := w.local_answer C r f b
    refine (close_columns α β a r e).mono (fun y z => ?_)
    change P α β y f b ∈ s
    rw [m _ _ C y f b (z f b)]
    exact k
  exact j.apply_eq_of_preconnectedSpace _ _

theorem Better.swap : P α β t f b = P α β t (!f) (!b) := by
  obtain ⟨_,e,m⟩ := w.local_answer C t f b
  obtain ⟨_,_,r⟩ := LampMirror.uniform C e
  obtain ⟨v,_,g⟩ := r 0
  exact (m _ _ C (v-t) _ _ (g t f b)).symm.trans (w.no_date C)

end ClockNetwork.LampTrials
