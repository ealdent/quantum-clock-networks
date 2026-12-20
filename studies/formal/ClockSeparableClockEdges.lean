import Formal.ClockSeparableClockSignal

/-!
Each bit test pairs adjacent vertices of a square. The
oscillation arises only from the two off-diagonal edges
parallel to the chosen bit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}

def edges (w : Site → ℂ) (j : Bool) : ℂ :=
  if j then conj (w (false,false)) * w (false,true) + conj (w (true,false)) * w (true,true)
  else conj (w (false,false)) * w (true,false) + conj (w (false,true)) * w (true,true)

theorem expansion (w : Site → ℂ) (j : Bool) :
    mean (projector j) w = weight w / 2 + (edges w j).re := by
  cases j <;>
    simp only [mean,dot,weight,Fintype.sum_prod_type,Fintype.sum_bool,ToneRead.first,
      ToneRead.second,average,edges,if_true,Bool.false_eq_true,if_false,Complex.add_re,
      Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply] <;> ring

theorem rotated (w : Site → ℂ) (j : Bool) (r s : ℝ) :
    edges (move r s w) j = spin (speed r j*s) * edges w j := by
  have a : spin 0 = 1 := by simp [spin,rotation]
  have b : ∀ x, conj (spin x) * spin x = 1 := fun x => by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,unit,one_pow,
      Complex.ofReal_one]
  cases j <;>
    simp only [edges,move,ToneRead.energy,speed,if_true,Bool.false_eq_true,if_false,add_zero,
      zero_add,zero_mul,one_mul,a,add_mul,ToneRead.add,map_mul]
  · linear_combination conj (w (false,true)) * spin s * w (true,true) * b (r*s)
  linear_combination conj (w (true,false)) * spin (r*s) * w (true,true) * b s

theorem formula (v : Joint → ℂ) (j : Bool) (r s : ℝ) :
    mean (detector r j s) v =
      weight (code v) / 2 + (spin (speed r j*s) * edges (code v) j).re := by
  rw [signal,expansion,moved_weight,rotated]

end ClockNetwork.SeparableClock
