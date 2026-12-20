import Formal.ClockBandFilterPhysical

/-!
Expand the mixed two-preparation law at origin zero.
The two Fourier labels are drawn independently. The
conclusive probability sums the response to each pair
of packets with the original normalization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandRead
open Readout Resonance Register Offset Apparatus Grouped

open BandFilter BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {w : Window d r} {a : Path r}


def pair (d : ℕ) (k l : Fin r) (e : Bool) (x : Two d) :=
  atom d k.val x.1 * (tone e x.2.1.val * atom d l.val x.2)

theorem incoming (d r : ℕ) (e : Bool) :
    ExchangeRead.twins (localClock d) (band d r) 0 BandFilter.delay e =
      ∑ k : Fin r, ∑ l : Fin r, (amount d r)^2 • ray (pair d k l e) := by
  have z : spin 0 = 1 := by simp [spin,rotation]
  ext x y : 1
  rw [ExchangeRead.twins,Matrix.kronecker_apply,zero_add]
  simp only [ExchangeRead.shifted,EnergyShell.rotate,ExchangeRead.phase,mul_zero,z,
    map_one,one_mul,mul_one,band,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,pair,
    BandFilter.tone,map_mul,Complex.ofReal_pow,localClock,ExchangeRead.localFreq,FlatClock.first]
  ring

theorem weighted (T : Operator Z) (u : Z → ℂ) (c : ℝ) :
    probability T (c • ray u) = c * mean T u := by
  rw [← prob_ray T u,probability,probability,Matrix.mul_smul,Matrix.trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul]

theorem mix (d r : ℕ) (T : Operator (Two d)) (e : Bool) :
    probability T (ExchangeRead.twins (localClock d) (band d r) 0 BandFilter.delay e) =
      ∑ k : Fin r, ∑ l : Fin r, amount d r ^ 2 * mean T (pair d k l e) := by
  simp only [incoming,MixedReference.sum_prob,weighted]

end ClockNetwork.BandRead
