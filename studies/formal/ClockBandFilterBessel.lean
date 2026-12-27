import Formal.ClockBandFilterQuarter

/-!
For one interval of pairs, the two corrected responses
fit in its weighted probability budget. This proof works
for every vector on paths, including vectors repeated
on paths with equal offset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


def amplitude (d r : ℕ) (f : Bool) : Form (Path r) where
  toFun v := ∑ a, (coeff d a:ℂ) * undo f (offset a) * v a
  map_add' u v := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

def base (v : Path r → ℂ) (a : Path r) := undo true (offset a) * v a

theorem apply (v : Path r → ℂ) (d : ℕ) (f : Bool) :
    amplitude d r f v = ∑ a, (coeff d a:ℂ) * undo f (offset a) * v a := rfl

theorem first (h : 4*r ≤ d) (v : Path r → ℂ) :
    dot (scale d) (pack d (base v)) = amplitude d r true v := by
  rw [dot,apply]
  exact sum_congr rfl fun _ _ => by rw [pack,base,fixed,← mul_assoc,square h,mul_assoc]

theorem second (h : 4*r ≤ d) (v : Path r → ℂ) :
    dot (axis d) (pack d (base v)) = amplitude d r false v := by
  rw [dot,apply]
  refine sum_congr rfl fun a _ => ?_
  rw [axis,map_mul,fixed,parity,map_pow,map_neg,map_one,pack,base,relative,
    ← square h a]
  ring

theorem bound (p : 0 < r) (h : 4*r ≤ d) (v : Path r → ℂ) :
    Complex.normSq (amplitude d r true v) + Complex.normSq (amplitude d r false v) ≤
      ∑ a, coeff d a * Complex.normSq (v a) := by
  have g := Resonance.bessel (modes p h) (pack d (base v))
  simp only [modes,first h,second h,mass h] at g
  apply g.trans_eq
  exact sum_congr rfl fun a _ => by
    rw [base,Complex.normSq_mul,Complex.normSq_eq_norm_sq (undo _ _),undo_unit,one_pow,
      one_mul]

end ClockNetwork.BandFilter
