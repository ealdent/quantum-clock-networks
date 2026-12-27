import Formal.ClockOddProbeShift

/-!
For three equally spaced ports the leading difference gains the factor 2 plus minus two to the mismatch order. Only a translation of all levels escapes the first-order test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}
open UnitaryClock (Model)
variable {U : Mat X} {C : Model U} {x y : X → ℂ}
variable {a t : ℝ} {z w : ℂ}

def probe (p f : X → ℝ) (t : ℝ) :=
  OddLag.wave p f t * OddLag.wave p f t * OddLag.wave p f (-2*t)

def response (p f : X → ℝ) (q g : Y → ℝ) (n : ℕ) :=
  coeff p f q g n * (2+(-2:ℂ)^n)

theorem limit (h : Mismatch p f q g n) (u : ∑ i, p i = 1) (v : ∑ i, q i = 1) :
    Tendsto (fun t : ℝ => (probe p f t - probe q g t)/(t:ℂ)^n)
      (𝓝[>] 0) (𝓝 (response p f q g n)) := by
  have a := OddPower.wave_limit f u 1
  have b := OddPower.wave_limit g v 1
  have c := OddPower.wave_limit f u (-2)
  have t := (((leading h (a:=1) (by norm_num)).mul (a.add b)).mul c).add
    ((b.mul b).mul (leading h (a:=-2) (by norm_num)))
  simp only [Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_ofNat,one_pow,mul_one,one_mul] at t
  rw [one_add_one_eq_two] at t
  rw [response,mul_add]
  refine t.congr' (Eventually.of_forall fun s => ?_)
  simp only [probe,delta,one_mul]
  ring

theorem factor (b : 2 ≤ n) : 2+(-2:ℂ)^n ≠ 0 := by
  intro a
  have e := congrArg norm (eq_neg_of_add_eq_zero_right a)
  rw [norm_pow,norm_neg,Complex.norm_ofNat] at e
  have w : (2:ℝ)^1 < 2^n := pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

theorem visible (h : Mismatch p f q g n) (u : ∑ i, p i = 1) (v : ∑ i, q i = 1)
    (s : OddLag.Centered p f) (r : OddLag.Centered q g) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), probe p f t ≠ probe q g t := by
  have a := mul_ne_zero (nonzero h) (factor (lower h u v s r))
  filter_upwards [(limit h u v).eventually_ne a] with t b
  exact fun w => b (by rw [w,sub_self,zero_div])

end ClockNetwork.OddProbe
