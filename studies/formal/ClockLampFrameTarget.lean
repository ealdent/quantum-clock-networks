import Formal.ClockLampFrameThree

/-!
A pattern matches the off-diagonal entries of a scaled,
conjugated matrix difference. Then the mean signed contrast is
known from the scale and the discriminant alone.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
variable (u v : I → ℂ)

def Fits (p : Pattern A I) (t : ℝ) :=
  ∀ i j, i ≠ j → p.corr i j = (t:ℂ) * conj (delta u v i j)

variable (p : Pattern A I) (t : ℝ)

omit [Fintype I] in
theorem reflects {i j : I} (g : p.corr i j = (t:ℂ)*conj (delta u v i j)) :
    p.corr j i = (t:ℂ)*conj (delta u v j i) := by
  rw [p.flip,g,map_mul,Complex.conj_ofReal,transpose u v i j]

theorem exact_mean (h : Balanced u v) (g : Fits u v p t) :
    p.toDraw.real (fun i => contrast u v (p.z i)) = t * (2 * area u v) := by
  have d (i j : I) :
      delta u v i j * p.corr i j = (t:ℂ)*(Complex.normSq (delta u v i j):ℂ) := by
    by_cases e : i=j
    · subst j
      simp [diagonal _ _ h]
    rw [g i j e,mul_left_comm,Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [p.diff,← trace u v h,Complex.ofReal_mul]
  simp only [d,Complex.ofReal_sum,mul_sum]

theorem signed (h : Balanced u v) (g : Fits u v p t) :
    |t * area u v| ≤ p.gain u v := by
  have e := p.absolute u v
  rw [exact_mean u v p t h g,mul_left_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
  linarith

end ClockNetwork.LampFrame
