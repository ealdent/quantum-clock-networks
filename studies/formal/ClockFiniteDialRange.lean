import Formal.ClockFiniteDialSpan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Use two pairs of certified roots to force a time span exceeding
788.6606865 at unit coupling. This concerns the labels on the full
time frame and does not bound the running time of a detector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

open Real Spectrum

def small := r20.value-r19.value
def next := r18.value-r17.value

theorem spacings : 0 < small ∧ small < next ∧
    small + next ≤ 15933811369555/10^15 := by
  have l := r17.low
  have t := r18.high
  have x := r19.low
  have u := r20.high
  have p := r17.high
  have q := r18.low
  norm_num [leftEnd] at l t x u p q
  refine ⟨sub_pos.mpr (earlier r19 r20 (by decide)),?_,?_⟩ <;>
    unfold small next <;> linarith only [l,t,x,u,p,q]

theorem span_clock {A : Type} [Fintype A] {a : ℝ} (R : Rule levels a A)
    (h : a ≠ 0) (L H : ℝ) (w : ∀ k, R.time k ∈ Set.Icc L H) :
    7886606865/10000000 < |a| * (H-L) := by
  obtain ⟨p,q,t⟩ := spacings
  have g := abs_pos.mpr h
  have j : |a*(levels 20-levels 19)| = |a| * small := by
    change |a*small| = _
    rw [abs_mul,abs_of_pos p]
  have k : |a*(levels 18-levels 17)| = |a| * next := by
    change |a*next| = _
    rw [abs_mul,abs_of_pos (p.trans q)]
  have e := R.span (i:=20) (j:=19) (k:=18) (l:=17) (by decide) (by decide) j k
    (mul_pos g p) (mul_lt_mul_of_pos_left q g) L H w
  rw [← mul_add,mul_comm |a|,mul_assoc] at e
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ small+next by linarith)
  linarith only [t,e,Real.pi_gt_d20]

end ClockNetwork.FiniteDial
