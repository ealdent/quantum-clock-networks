import Formal.ClockBand48Cosines

/-!
Write the gain of each ordered hidden-mode pair using three real ratios. The factors are monotone on the required unit square.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Band48
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate
variable {a b c x u v : ℝ} {d r D : ℕ} {k l : Fin r} {z : ℂ}


def ratio (a x : ℝ) := (a+x)/(1+a)
def product (a b x : ℝ) := (ratio 1 x * ratio a x * ratio b x)^2
def score (a b : ℝ) := (7/8:ℝ)^2 * ((3+4*product a b a+2*product a b b)/9)

theorem ratio_mono (p : 0 ≤ a) (h : a ≤ b) (s : x ≤ u) (t : u ≤ 1) :
    ratio a x ≤ ratio b u := by
  have n := p.trans h
  rw [ratio,ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right s n,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr t)]

theorem product_mono {y : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (g : 0 ≤ x)
    (h : a ≤ u) (j : b ≤ v) (l : x ≤ y) (w : y ≤ 1) :
    product a b x ≤ product u v y := by
  have i := ratio_mono zero_le_one le_rfl l w
  have k := ratio_mono p h l w
  have t := ratio_mono q j l w
  have n : 0 ≤ ratio 1 x := by unfold ratio; positivity
  have m : 0 ≤ ratio a x := by unfold ratio; positivity
  have z : 0 ≤ ratio b x := by unfold ratio; positivity
  have e := mul_le_mul i k m (n.trans i)
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg n m) z)
    (mul_le_mul e t z ((mul_nonneg n m).trans e)) _

theorem monotone (p : 0 ≤ a) (q : 0 ≤ b) (h : a ≤ u) (j : b ≤ v)
    (s : u ≤ 1) (t : v ≤ 1) : score a b ≤ score u v := by
  unfold score
  linarith only [product_mono p q p h j h s,product_mono p q q h j j t]

theorem factor (h : ‖z‖ = 1) (u : ℝ) :
    Complex.normSq (BandFilter.response u z) = ratio u z.re ^ 2 := by
  rw [BandFilter.value u h,Complex.normSq_eq_norm_sq,norm_mul,h,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

end ClockNetwork.Band48
