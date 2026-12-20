import Formal.ClockCloningParity

/-!
The success budget of a single shift is a sum of squared row amplitudes. At even dimension the two available shifts can share the tied row.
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

def width (d : ℕ) [NeZero d] (a : ℝ) := ∑ q : ZMod d, perEntry a q ^ 2
def tie (d : ℕ) [NeZero d] (a : ℝ) := perEntry a (upper d)^2
def rate (d : ℕ) [NeZero d] (a : ℝ) := volume d a / width d a / d

theorem width_pos (h : 0 ≤ a) : 0 < width d a :=
  sum_pos (fun q _ => pow_pos (entry_pos h q) 2) univ_nonempty

theorem tie_pos (h : 0 ≤ a) : 0 < tie d a := pow_pos (entry_pos h _) _

theorem odd_width (p : center d = upper d) :
    Cloning.peak d a = 2 * width d a := by
  have g : (center d).val = (upper d).val := congrArg ZMod.val p
  rw [center_val,middle,upper_val] at g
  unfold Cloning.peak width
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have u := q.val_lt
  rw [copies,if_neg (by omega)]

theorem even_width (p : center d ≠ upper d) :
    Cloning.peak d a + tie d a = 2 * width d a := by
  have g : (center d).val ≠ (upper d).val := fun t => p (ZMod.val_injective d t)
  rw [center_val,middle,upper_val] at g
  have k : tie d a = ∑ q : ZMod d, if q = upper d then perEntry a q ^ 2 else 0 := by
    simp [tie]
  rw [Cloning.peak,k,← sum_add_distrib,width,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have u := q.val_lt
  have v : q.val = d - q.val ↔ q = upper d := by
    rw [← (ZMod.val_injective d).eq_iff,upper_val];omega
  simp only [copies,v]
  split <;> ring

theorem compare (h : 0 ≤ a) :
    rate d a = Cloning.success d a * (Cloning.peak d a / (2 * width d a)) := by
  have x := width_pos (d:=d) h
  have y := peak_pos (d:=d) h
  have z := Ensemble.dp d
  rw [rate,Cloning.success]
  field_simp

end Single

end ClockNetwork.Cloning
