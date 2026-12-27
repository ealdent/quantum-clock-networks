import Formal.ClockLampMirrorReflection

/-!
The asymmetric range has a unique perfect positive peak
and no perfect negative one. A complete list of 14 exact
contrasts therefore determines which column was bright.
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

theorem extend_neg (o : Setting α β) (p : Setting μ ν) (d : Resolved a h)
    (e : ∀ i < 14, record α β a h t f i = -record μ ν a h u g i) (s : ℝ) :
    reading α β a t f s = -reading μ ν a u g s := by
  let c := data α β a t f
  let b := fun j => -data μ ν a u g j
  have n (r : ℝ) : Onset.signal lines (frequency a) b r =
      (↑(-reading μ ν a u g r):ℂ) := by
    rw [Complex.ofReal_neg,series p]
    simp [Onset.signal,b,sum_neg_distrib]
  have l (j : Edge) (w : j ∈ lines) : c j = b j := by
    obtain ⟨L,K,_,m,v⟩ := recover d w
    have y := m (grid lines (frequency a) h c) (grid lines (frequency a) h b)
      0 (fun i r => by
        change ‖Onset.signal _ _ (data α β a t f) _ - Onset.signal _ _ b _‖ ≤ _
        rw [n,← series o]
        have v' := e i r
        unfold LampDirection.record at v'
        rw [v',sub_self,norm_zero])
    rw [v,v,mul_zero] at y
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm y (norm_nonneg _)))
  apply Complex.ofReal_injective
  rw [series o,← n]
  exact sum_congr rfl fun i w => congrArg (· * _) (l i w)

theorem no_swap (C : Calibrated α β a) (D : Calibrated μ ν a) (d : Resolved a h) :
    ¬ (∀ i < 14, record α β a h t f i = -record μ ν a h u g i) := by
  intro e
  let s := if f then -t else t
  have r := extend_neg C.toSetting D.toSetting d e s
  have z : reading α β a t f s = 1 := by
    apply C.marker.mpr
    cases f <;> simp [s]
  rw [z,LampDirection.reading] at r
  linarith [(D.range (u + if g then s else -s)).1]

end ClockNetwork.LampMirror
