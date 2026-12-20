import Formal.ClockWindowCertMass

/-!
The full phase measurement has an attained, coupling-independent
minimum after rescaling. Narrow numerical bounds in the final
implication require two certificate inputs. Their large data arrays
are verified separately by check_clock_window.py.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

open Spectrum

theorem monotone (f : feasible ω L) (g : L ≤ H) : feasible ω H :=
  convexHull_mono (Set.image_mono (Set.Icc_subset_Icc_right g)) f

theorem bracket {T : ℝ} (m : IsLeast (possible 1) T)
    (d : Negative (gap 1) L) (e : Positive (gap 1) H) :
    L < T ∧ T ≤ H := by
  have f := (criterion one_ne_zero).mp m.1
  constructor
  · by_contra! k
    exact d.sound (monotone f.2 (by linarith))
  have j := (e.support none).1.trans (e.support none).2
  exact m.2 ((criterion one_ne_zero).mpr ⟨by linarith,e.sound⟩)

def attains (a T : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (R : Rule levels a J),
    28 ≤ Fintype.card J ∧ Fintype.card J ≤ 745 ∧ Function.Injective R.time ∧
    (∀ i, R.time i ∈ Set.Icc (-(T/2/|a|)) (T/2/|a|)) ∧
    (∃ i, R.time i = -(T/2/|a|)) ∧ ∃ j, R.time j = T/2/|a|

theorem optimal {T : ℝ} (h : a ≠ 0) (m : IsLeast (possible a) T) : attains a T := by
  obtain ⟨J,k,R,j,b,g,w⟩ := build h ((criterion h).mp m.1).2
  refine ⟨J,k,R,j,b,g,w,endpoints m h R ?_ w⟩
  have u := abs_ne_zero.mpr h
  field_simp
  ring

theorem result : ∃ T, 7886606865/10000000 < T ∧ T ≤ 2498098455880/10^9 ∧
    (∀ a : ℝ, a ≠ 0 → IsLeast (possible a) T ∧ attains a T) ∧
    (Negative (gap 1) (107866688/10^5) → Positive (gap 1) (107866689/10^5) →
      107866688/10^5 < T ∧ T ≤ 107866689/10^5) := by
  obtain ⟨T,l,u,h⟩ := least
  exact ⟨T,l,u,fun a j => ⟨h a j,optimal j (h a j)⟩,bracket (h 1 one_ne_zero)⟩

end ClockNetwork.WindowCert
