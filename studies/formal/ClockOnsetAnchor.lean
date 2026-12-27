import Formal.ClockOnsetEcho

/-!
Complete the measurement with one label at the target. Every
other time can lie arbitrarily far before it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {Y : Type} [Fintype Y] {a t : ℝ} (D : Echo a t Y)
namespace Echo

def times : Option Y → ℝ
  | none => t
  | some i => D.time i

def masses : Option Y → ℝ
  | none => 1/745
  | some i => (744/745) * D.prob i

theorem unit : ∑ i, D.masses i = 1 := by
  rw [Fintype.sum_option]
  simp only [masses,← mul_sum,D.total]
  norm_num

theorem cancel (g : labels) :
    ∑ i, (D.masses i:ℂ) * rotation (gap a g) (D.times i) = 0 := by
  rw [Fintype.sum_option]
  simp only [masses,times,Complex.ofReal_mul,mul_assoc,← mul_sum,D.phase]
  push_cast
  ring

def readout : Rule levels a (Option Y) where
  time := D.times
  prob := D.masses
  total := D.unit
  positive i := by
    cases i with
    | none => norm_num [masses]
    | some j => exact mul_pos (by norm_num) (D.positive j)
  zero i j p := by
    obtain ⟨g,d|d⟩ := all_gaps a i j p
    · rw [← d]; exact D.cancel g
    have h := congrArg (conj : ℂ → ℂ) (D.cancel g)
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,d,neg_neg,map_zero] using h

theorem injective (v : ∀ i, D.time i < t) : Function.Injective D.readout.time := by
  rintro (_|i) (_|j) h
  · rfl
  · exact ((v j).ne' h).elim
  · exact ((v i).ne h).elim
  exact congrArg some (D.distinct h)

end Echo

end Past

end ClockNetwork.Onset
