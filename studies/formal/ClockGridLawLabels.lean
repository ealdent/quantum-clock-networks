import Formal.ClockGridLawNodes

/-!
A single phase rotation of the sampled law has no effect on its centered energy distribution. Evaluate the decoder first at arbitrary points, then at every node.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (wave mass center mean)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

theorem tests (h : Same (weights p) Z (weights q) W) (F : ℂ → ℝ) :
    ∑ i, p i * F (Z i) = ∑ j, q j * F (W j) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,weights] using h (fun a => (F a : ℂ))

theorem decoder (h : Same (weights p) Z (weights q) W) (t : ℝ) :
    decode p Z t = decode q W t := by
  funext a
  exact tests h (fun b => (a * conj b).arg / t)

theorem centered_law (s : ∑ i, p i = 1) (r : ∑ j, q j = 1) (z : 0 < t)
    (a : Near f t) (b : Near g t) (c : u * conj u = 1) (d : v * conj v = 1)
    (h : Same (weights p) (node f t u) (weights q) (node g t v)) :
    OddLag.mass p (center p f) = OddLag.mass q (center q g) := by
  funext y
  have l := tests h (fun m => if decode p (node f t u) t m = y then 1 else 0)
  simp only [label s a c z] at l
  rw [decoder h t] at l
  simpa only [label r b d z,mul_ite,mul_one,mul_zero,OddLag.mass,sum_filter] using l

end ClockNetwork.GridLaw
