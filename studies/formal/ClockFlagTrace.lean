import Formal.ClockFlagSlice

/-!
Trace all other registers for any squared local response.
Three distinct hidden words give the same idle state. The
fourth hidden word carries a coherent sum of two local vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

def Quad (f : (Window d → ℂ) → ℝ) :=
  ∀ (c : ℂ) (v : Window d → ℂ), f (c • v) = Complex.normSq c * f v

variable (A B : Family (ZMod d) X) (w : Offset.Policy d)
variable (f : (Window d → ℂ) → ℝ) (h : Quad f)
include h

theorem sum_banks (p : Choice d) (a b : Bool) :
    ∑ z, f (part (encode A B w) p a b z) =
      Complex.normSq (w p) / 5 * f (packetAt p a b) := by
  have e (j : ZMod d) : ∑ z, Complex.normSq ((offsets A B).vec j z) = 1 := by
    apply Complex.ofReal_injective
    change (weight ((offsets A B).vec j) : ℂ) = _
    rw [← dot_self,Family.orth,if_pos rfl,Complex.ofReal_one]
  simp only [slices,h _ _,map_mul,amp_unit,← sum_mul,← mul_sum,e]
  ring

def recordMean (i : ZMod d) := (3*f (idle d)+f (tag 1 i))/5

theorem local_trace :
    localSum f (encode A B w) =
      ∑ p, Complex.normSq (w p)*recordMean f (p.1-p.2) := by
  unfold localSum
  refine sum_congr rfl fun p _ => ?_
  simp only [sum_banks A B w f h,Fintype.sum_bool,packetAt,recordMean,
    Bool.false_eq_true,false_and,and_false,true_and,if_true,if_false]
  ring

theorem input_trace (x : ZMod d) (ψ : Source d) :
    localSum f (prepare A B (Meter.ket x) ψ) =
      ∑ y, Complex.normSq (ψ y)*recordMean f (x-y) := by
  rw [prepare,local_trace _ _ _ _ h,Fintype.sum_prod_type,sum_eq_single x]
  · simp [inputs,pairWave,Meter.ket]
  · intro z _ e
    simp [inputs,pairWave,Meter.ket,Ne.symm e]
  simp

theorem two_dials (x y : ZMod d) :
    localSum f (prepare A B (Meter.ket x) (Meter.ket y)) = recordMean f (x-y) := by
  rw [input_trace A B f h]
  simp [Meter.ket]

end ClockNetwork.Flag
