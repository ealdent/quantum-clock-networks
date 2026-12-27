import Formal.ClockToneReadDecision

/-!
A normalized equatorial qubit and the sharp test for its
zero phase. Choosing plus rather than minus in the unit
complex exponential fixes the orientation convention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}
open Witness Selection Monitor

def bit (x : ℝ) (j : Bool) := spin (if j then x else 0) / (↑(√2) : ℂ)
def yes := Selection.outer (bit 0)

theorem coordinate (x : ℝ) (j : Bool) : Complex.normSq (bit x j) = 1/2 := by
  rw [bit,map_div₀,Complex.normSq_eq_norm_sq,unit,one_pow,
    Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]

theorem normalized (x : ℝ) : weight (bit x) = 1 := by
  simp only [weight,Fintype.sum_bool,coordinate]
  norm_num

theorem sharp : Storage.Sharp yes := by
  refine ⟨outer_sym _,fun u => ?_⟩
  rw [yes,outer_apply,outer_apply,dot_scale_r,dot_self,normalized,Complex.ofReal_one,
    mul_one]

theorem amplitude (x : ℝ) : dot (bit 0) (bit x) = (1+spin x)/2 := by
  have e : spin 0 = 1 := by simp [spin,rotation]
  have l : (↑(√2):ℂ)^2 = 2 := by rw [← Complex.ofReal_pow]; norm_num
  simp only [dot,Fintype.sum_bool,bit,if_true,Bool.false_eq_true,if_false,ite_self,e,
    map_div₀,map_one,Complex.conj_ofReal,div_mul_div_comm,← sq,l]
  ring

theorem born (x : ℝ) : mean yes (bit x) = DualTone.chance x := by
  rw [mean,yes,outer_apply,dot_scale_r,← dual (bit 0) (bit x),Complex.mul_conj,
    Complex.ofReal_re,amplitude,map_div₀,Complex.normSq_add,map_one,
    Complex.normSq_eq_norm_sq,unit,one_pow,one_mul,Complex.conj_re,(components x).1]
  norm_num [DualTone.chance]
  ring

end ClockNetwork.ToneRead
