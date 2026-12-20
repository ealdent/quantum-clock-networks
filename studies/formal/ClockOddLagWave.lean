import Formal.ClockOddLagOrder

/-!
The characteristic function of the weighted levels. Centering multiplies it by a linear phase. A symmetric spectrum has a real characteristic function, even with degenerate levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology

def wave (p f : X → ℝ) (t : ℝ) := ∑ i, (p i:ℂ) * spin (f i * t)
def phase (p f : X → ℝ) (t : ℝ) := spin (mean p f * t)

theorem zero (h : ∑ i, p i = 1) (f : X → ℝ) : wave p f 0 = 1 := by
  simp only [wave,mul_zero,spin,rotation,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    ← Complex.ofReal_sum,h,Complex.ofReal_one]

theorem continuous (p f : X → ℝ) : Continuous (wave p f) := by
  unfold wave spin rotation
  fun_prop

theorem negative (p f : X → ℝ) (t : ℝ) : wave p f (-t) = conj (wave p f t) := by
  simp only [wave,mul_neg,map_sum,map_mul,Complex.conj_ofReal,ToneRead.conj_spin]

theorem real (h : Symmetric p f) (t : ℝ) : conj (wave p f t) = wave p f t := by
  have k := reflected h (fun y => spin (y*t))
  simp only [Complex.real_smul,neg_mul] at k
  simp only [wave,map_sum,map_mul,Complex.conj_ofReal,ToneRead.conj_spin]
  exact k.symm

theorem centered_wave (p f : X → ℝ) (t : ℝ) :
    wave p f t = phase p f t * wave p (center p f) t := by
  rw [wave,wave,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,phase,← ToneRead.add,center,sub_mul,add_sub_cancel]

theorem unit_phase (p f : X → ℝ) (t : ℝ) : Complex.normSq (phase p f t) = 1 := by
  rw [phase,Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]

theorem increment (p f : X → ℝ) (u v : ℝ) :
    phase p f (v-u) = conj (phase p f u) * phase p f v := by
  rw [phase,phase,phase,ToneRead.conj_spin,← ToneRead.add,sub_eq_neg_add,mul_add,mul_neg]

end ClockNetwork.OddLag
