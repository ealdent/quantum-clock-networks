import Formal.ClockCloningSingleBound

/-!
Retain one of the two optimal filters and rescale it to the largest admissible amplitude. Its success remains independent of phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Single
open Unique Operational

def gain (d : ℕ) [NeZero d] (a : ℝ) := Cloning.peak d a / width d a
def scale (d : ℕ) [NeZero d] (a : ℝ) : ℂ := ↑(Real.sqrt (gain d a))
def operator (d : ℕ) [NeZero d] (a : ℝ) (b : Bool) : Unit → Matrix3 d :=
  fun _ i j k => scale d a * place d a b i j k

theorem scale_sq (h : 0 ≤ a) : Complex.normSq (scale d a) = gain d a := by
  rw [scale,Complex.normSq_ofReal,← sq]
  exact Real.sq_sqrt (div_pos (peak_pos h) (width_pos h)).le

theorem input_bound (h : 0 ≤ a) (b : Bool) (i : ZMod d) :
    gain d a * (filters d a b).load i ≤ 1 := by
  have u := peak_pos (d:=d) h
  have v := width_pos (d:=d) h
  simp only [gain,Piece.load,emitted h,← sum_div]
  field_simp
  unfold width
  refine sum_le_sum fun q _ => ?_
  exact mul_le_of_le_one_left (sq_nonneg _) (by unfold hit;split <;> norm_num)

variable (b : Bool)

theorem apply_one (u : Row d) (j k : ZMod d) :
    applyMap (operator d a b ()) u j k =
      scale d a * applyMap (place d a b) u j k := by
  simp only [operator,applyMap,mul_sum,mul_assoc]

theorem output_one (h : 0 ≤ a) (u : Row d) :
    normOut (operator d a b ()) u = gain d a * normOut (place d a b) u := by
  simp only [normOut,apply_one,map_mul,scale_sq h,mul_sum]

theorem contract (h : 0 ≤ a) : Contractive (operator d a b) := by
  intro u
  rw [Fintype.sum_unique,output_one b h,output_load,weight,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (input_bound h b i)

theorem flat (h : 0 ≤ a) (z : Circle) :
    normOut (operator d a b ()) (input d z) = rate d a := by
  rw [output_one b h,output_load]
  simp only [uniform_input,← sum_mul,Piece.sum_load,mass_formula h,rate,gain]
  have u := peak_pos (d:=d) h
  have v := width_pos (d:=d) h
  have w := Ensemble.dp d
  field_simp

end Single

end ClockNetwork.Cloning
