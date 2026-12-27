import Formal.ClockFlagGame

/-!
Transform the d possible coherent packets by the Fourier
basis. Every mode has unit mass on the written labels.
Only the constant mode sees the idle amplitude.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (η : ℝ) (q : ZMod d)
theorem mode :
    Witness.change (tag η) q =
      packet ((∑ j, four q j)*η) (four q) := by
  funext z
  rcases z with ⟨a,j⟩
  cases a
  · simp only [Witness.change,expand,tag,packet,Bool.false_eq_true,if_false,sum_mul,mul_assoc]
  simp [Witness.change,expand,tag,packet,Meter.ket]

theorem uniform_mode :
    (∑ j, four q j) = amp d*(if q=0 then (d:ℂ) else 0) := by
  simp only [four,← mul_sum]
  congr 1
  exact Circle.harmonic_sum q

theorem mode_weight :
    weight (Witness.change (tag η) q) =
      1 + if q=0 then (d:ℝ)*η^2 else 0 := by
  rw [mode]
  have w : weight (packet ((∑ j, four q j)*η) (four q)) =
      Complex.normSq ((∑ j, four q j)*η) + 1 := by
    apply Complex.ofReal_injective
    rw [← dot_self,packet_dot,four_orth,if_pos rfl,Complex.ofReal_add,
      Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
  rw [w,uniform_mode,map_mul,map_mul,amp_unit,Complex.normSq_ofReal]
  by_cases h : q=0
  · have u : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    rw [if_pos h,if_pos h,← Complex.ofReal_natCast,Complex.normSq_ofReal]
    field_simp
    ring
  simp [h]

end ClockNetwork.Flag
