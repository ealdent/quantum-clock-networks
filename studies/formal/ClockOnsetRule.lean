import Formal.ClockOnsetPreserve

/-!
The 372 gap coordinates plus their conjugates cover all the
frequencies required by a phase measurement. Restore a valid
rule while protecting finite designated readings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum
open scoped ComplexConjugate
variable {J A Y : Type} [Fintype A] [Fintype Y] [Fintype J] {a : ℝ}

omit [Fintype J] in
theorem restore {τ : J → ℝ} {r u : Y → ℝ} (R : Rule levels a A)
    (m : ∑ i, u i • features (gap a) τ (r i) =
      ∑ i, R.prob i • features (gap a) τ (R.time i)) (i j : Fin 28) (d : i ≠ j) :
    ∑ k, (u k:ℂ) * rotation (a*(levels i-levels j)) (r k) = 0 := by
  have h (g : labels) : ∑ k, (u k:ℂ) * rotation (gap a g) (r k) = 0 := by
    rw [moment m]
    exact R.zero _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp g.property).1).2)
  obtain ⟨g,l|l⟩ := all_gaps a i j d
  · rw [← l]
    exact h g
  have z := congrArg (conj : ℂ → ℂ) (h g)
  simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,l,neg_neg,map_zero] using z

omit [Fintype Y] in
theorem thin (R : Rule levels a A) (τ : J → ℝ) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a Y),
      Fintype.card Y ≤ 745 + Fintype.card J ∧ Function.Injective D.time ∧
      (∀ i, D.time i ∈ Set.range R.time) ∧
      ∀ j i, R.time i = τ j → ∃ k, D.time k = τ j ∧ R.prob i ≤ D.prob k := by
  obtain ⟨Y,y,r,u,b,z,p,w,n,m⟩ := Onset.compress (gap a) τ R.time R.prob (fun i => (R.positive i).le) R.total
  refine ⟨Y,y,⟨r,u,p,w,restore R m⟩,?_,b,z,protect m b R.positive⟩
  rw [FiniteDial.count] at n
  omega

end ClockNetwork.Onset
