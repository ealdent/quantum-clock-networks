import Formal.ClockOddLagSilent

/-!
Use the complex exponential Taylor remainder along a real ray. The little-o bound remains valid when the frequency is zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

def approx (a : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (m+1), ((a:ℂ)*Complex.I*t)^j / j.factorial

theorem remainder (a : ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => (spin (a*t) - approx a m t) / (t:ℂ)^m) (𝓝 0) (𝓝 0) := by
  let h (t : ℝ) := (a:ℂ)*Complex.I*t
  have p : Tendsto h (𝓝 0) (𝓝 0) := by
    have e : Continuous h := by unfold h;fun_prop
    simpa [h] using e.continuousAt (x:=0) |>.tendsto
  have b := (Complex.exp_sub_sum_range_succ_isLittleO_pow m).comp_tendsto p
  have z : (fun t : ℝ => spin (a*t) - approx a m t) =o[𝓝 0] fun t => (a*Complex.I)^m * (t:ℂ)^m := by
    have g (t : ℝ) : spin (a*t) = Complex.exp (h t) := by
      rw [spin,rotation,mul_one,Complex.ofReal_mul]
      unfold h
      ring_nf
    simpa only [Function.comp_def,g,h,approx,mul_pow] using b
  exact (z.of_const_mul_right).tendsto_div_nhds_zero

def polynomial (p f : X → ℝ) (m : ℕ) (t : ℝ) :=
  ∑ i, (p i : ℂ) * approx (f i) m t

theorem error (p f : X → ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => (OddLag.wave p f t - polynomial p f m t) / (t:ℂ)^m) (𝓝 0) (𝓝 0) := by
  have e (i : X) (_ : i ∈ univ) :
      Tendsto (fun t : ℝ => (p i:ℂ) * ((spin (f i*t) - approx (f i) m t) / (t:ℂ)^m))
        (𝓝 0) (𝓝 0) := by
    simpa using (remainder (f i) m).const_mul (p i:ℂ)
  simpa only [OddLag.wave,polynomial,← sum_sub_distrib,sum_div,← mul_div_assoc,mul_sub,
    sum_const_zero] using tendsto_finset_sum univ e

end ClockNetwork.OddPower
