import Formal.ClockLampDirectionDistinct

/-!
A line of the contrast spectrum is indexed by an ordered
pair of occupied bands. Its complex coefficient factors into
two positive weights and a phase difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

abbrev Edge := Fin 5 × Fin 5
def tag (α β : ℂ) (i : Fin 5) := mask α β (idx2 i)
def line (α β : ℂ) (e : Edge) :=
  (LampLimit.mass e.1:ℂ)*LampLimit.mass e.2*
    (1-tag α β e.1 * conj (tag α β e.2))

theorem unit (o : Setting α β) (i : Fin 5) : Complex.normSq (tag α β i) = 1 := by
  unfold tag mask
  split <;> [exact o.first;split <;> [exact o.second;simp]]

theorem as_delta (i j : Fin 5) :
    LampFrame.delta (amplitudes 1 1) (amplitudes α β) i j = line α β (i,j) := by
  have b (i : Fin 5) : mask 1 1 (idx2 i) = 1 := by simp [mask]
  simp only [LampFrame.delta,amplitudes,b,map_mul,map_one,Complex.conj_ofReal,line,tag]
  ring

theorem nonzero (o : Setting α β) {i j : Fin 5} (h : tag α β i ≠ tag α β j) :
    line α β (i,j) ≠ 0 := by
  have p (k : Fin 5) : (LampLimit.mass k:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LampReturn.positive k).ne'
  refine mul_ne_zero (mul_ne_zero (p i) (p j)) (sub_ne_zero.mpr fun e => ?_)
  have f := unit_pair (unit o j)
  apply h
  linear_combination -(tag α β j * e + tag α β i * f)

theorem conjugate (o : Setting α β) (i j : Fin 5) :
    conj (line α β (i,j)) =
      -(line α β (i,j)) * (conj (tag α β i) * tag α β j) := by
  simp only [line,map_mul,map_sub,map_one,starRingEnd_self_apply,
    Complex.conj_ofReal]
  have w := unit_pair (unit o i)
  have p := unit_pair (unit o j)
  linear_combination -((LampLimit.mass i:ℂ)*LampLimit.mass j) *
    (tag α β j * conj (tag α β j) * w + p)

end ClockNetwork.LampDirection
