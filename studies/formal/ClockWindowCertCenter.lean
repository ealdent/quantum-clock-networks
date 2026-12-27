import Formal.ClockFiniteDialResult

/-!
Rescale and fold an arbitrary finite rule about the midpoint of any
containing interval. Real moments of the unsigned gaps then vanish.
No assumption of a symmetric input distribution is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

def curve (ω : G → ℝ) (t : ℝ) (g : G) := cos (ω g * t)

def folded (R : Rule E a A) (m : ℝ) (i : A) := |a| * |R.time i-m|

theorem inside (R : Rule E a A) (w : ∀ i, R.time i ∈ Set.Icc L H)
    (d : |a| * (H-L) ≤ 2*r) (i : A) :
    folded R ((L+H)/2) i ∈ Set.Icc 0 r := by
  have h := w i
  have b : |R.time i-(L+H)/2| ≤ (H-L)/2 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨mul_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg a)).trans (by linarith)

def FromPairs (E : I → ℝ) (ω : G → ℝ) :=
  ∀ g, ∃ i j, i ≠ j ∧ ω g = |E i-E j|

theorem average (R : Rule E a A) (h : FromPairs E ω) (m : ℝ) :
    ∑ i, R.prob i • curve ω (folded R m i) = 0 := by
  ext g
  obtain ⟨u,v,e,t⟩ := h g
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,curve,folded,Pi.zero_apply,t]
  simpa only [abs_mul,mul_assoc,mul_left_comm] using R.centered e m

theorem inhabited (R : Rule E a A) : Nonempty A := by
  by_contra! h
  have t := R.total
  simp at t

end ClockNetwork.WindowCert
