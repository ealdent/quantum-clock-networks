import Formal.ClockBandReadRate

/-!
Separate the loss at the two ends of the ladder
from attenuation in the Fourier filter. The resulting
bound is explicit in both rank and ladder length.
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


def error (d r : ℕ) : ℝ := 4*r/(d:ℝ) + r * arc d r ^ 2

theorem lower (p : 0 < r) (h : 4*r ≤ d) :
    edge d r ^ 2 * pass d r ^ 2 ≤ rate d r := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
  have a : (∑ _ : Fin r, ∑ _ : Fin r, pass d r ^ 2) ≤
      ∑ k : Fin r, ∑ l : Fin r, gain d k l :=
    sum_le_sum fun k _ => sum_le_sum fun l _ => accuracy h l k
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  exact le_trans (le_of_eq (by ring)) a

theorem length (p : 0 < r) (h : 4*r ≤ d) :
    edge d r = 1 - 2*r/(d:ℝ) := by
  have b : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [edge,Nat.cast_sub (by omega : 2*r ≤ d),Nat.cast_mul,Nat.cast_ofNat,
    sub_div,div_self b]

theorem size (p : 0 < r) (h : 4*r ≤ d) : edge d r ^ 2 ≤ 1 := by
  have a : 0 ≤ edge d r := by unfold edge;positivity
  have u : edge d r ≤ 1 := by
    rw [length p h]
    exact sub_le_self _ (by positivity)
  nlinarith

theorem guaranteed (p : 0 < r) (h : 4*r ≤ d) : 1 - error d r ≤ rate d r := by
  have l : 1 - 4*r/(d:ℝ) ≤ edge d r ^ 2 := by
    rw [length p h]
    have a : 4*r/(d:ℝ) = 2 * (2*r/(d:ℝ)) := by ring
    rw [a]
    nlinarith [sq_nonneg (2*r/(d:ℝ))]
  have a := mul_le_mul_of_nonneg_left (BandFilter.loss d r) (sq_nonneg (edge d r))
  have b := mul_le_mul_of_nonneg_right (size p h)
    (by positivity : 0 ≤ (r:ℝ) * arc d r ^ 2)
  unfold error
  linarith [lower p h]

theorem closed (d r : ℕ) :
    error d r = 4*r/(d:ℝ) + 4*π^2*(r:ℝ)^3/(d:ℝ)^2 := by
  rw [error,BandFilter.arc,BandClock.tick]
  ring

end ClockNetwork.BandRead
