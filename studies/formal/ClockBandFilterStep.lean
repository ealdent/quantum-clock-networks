import Formal.ClockBandClockPrivate

/-!
A three-point probability distribution with a prescribed
pair of zeros on the unit circle. On the opposite arc its
phase-corrected gain is at least the real part of the
input.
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


def tri (u : ℝ) (k : Fin 3) := (if k = 1 then 2*u else 1) / (2*(1+u))
def response (u : ℝ) (z : ℂ) := ∑ k : Fin 3, (tri u k:ℂ) * z ^ k.val

theorem nn (p : 0 ≤ u) (k : Fin 3) : 0 ≤ tri u k := by
  unfold tri
  split <;> positivity

theorem total (p : 0 ≤ u) : ∑ k : Fin 3, tri u k = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [tri,show (2:Fin 3) ≠ 1 by decide]
  field_simp
  ring

theorem polynomial (u : ℝ) (z : ℂ) :
    response u z = (1+2*(u:ℂ)*z+z^2)/(2*(1+u)) := by
  rw [response,Fin.sum_univ_three]
  simp only [tri,if_neg (show (2:Fin 3) ≠ 1 by decide), if_neg (show (0:Fin 3) ≠ 1 by decide),
    Fin.val_zero,Fin.val_one,show (2:Fin 3).val = 2 by rfl,pow_zero,pow_one]
  push_cast
  ring

theorem value (u : ℝ) (g : ‖z‖ = 1) :
    response u z = z * (↑((u+z.re)/(1+u)) : ℂ) := by
  have q : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,g,one_pow,Complex.ofReal_one]
  have a := Complex.add_conj z
  push_cast at a
  have l : 1 + 2 * (u:ℂ) * z + z ^ 2 = 2*z*((u:ℂ)+z.re) := by
    linear_combination z * a - q
  rw [polynomial,l]
  push_cast
  rw [mul_assoc (2:ℂ),mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0),mul_div_assoc]

theorem kill (g : ‖z‖ = 1) : response z.re (-z) = 0 := by
  rw [value z.re (by rw [norm_neg,g] : ‖-z‖ = 1)]
  simp

theorem gain (p : 0 ≤ u) (g : ‖z‖ = 1) : z.re ≤ ‖response u z‖ := by
  rw [value u g,norm_mul,g,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  apply (le_div_iff₀ (by positivity : 0 < 1+u)).mpr
  have e : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq g
  nlinarith

end ClockNetwork.BandFilter
