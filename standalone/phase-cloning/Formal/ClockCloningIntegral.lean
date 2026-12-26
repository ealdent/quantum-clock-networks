import Formal.ClockCloningHarmonic

/-!
Integrate the squared modulus of a finite Fourier sum. This is
applied only after combining amplitudes with the same integer shift.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

def polynomial (n : J → ℤ) (u : J → ℂ) (z : Circle) := ∑ i, u i * mode (n i) z

theorem pair_int (m n : ℤ) (u v : ℂ) :
    Integrable (fun z => (u * mode m z) * conj (v * mode n z)) RingHaar.uniform := by
  have t : Continuous (fun z => (u * mode m z) * conj (v * mode n z)) := by fun_prop
  exact t.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem parseval {n : J → ℤ} (p : Function.Injective n) (u : J → ℂ) :
    (∫ z, Complex.normSq (polynomial n u z) ∂RingHaar.uniform) = weight u := by
  let f (i j : J) (z : Circle) := u i * mode (n i) z * conj (u j * mode (n j) z)
  have a (i : J) : Integrable (fun z => ∑ j, f i j z) RingHaar.uniform :=
    integrable_finset_sum _ (fun _ _ => pair_int ..)
  have b (z : Circle) : (Complex.normSq (polynomial n u z):ℂ) = ∑ i, ∑ j, f i j z := by
    simp only [← Complex.mul_conj,polynomial,map_sum,sum_mul,mul_sum,f]
    rw [sum_comm]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [b]
  rw [integral_finset_sum _ (fun i _ => a i),weight,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun _ _ => pair_int ..)]
  simp only [mode_pair,p.eq_iff]
  simp [Complex.mul_conj]

theorem integrate_sum (f : J → Circle → ℝ) (c : ∀ j, Continuous (f j)) :
    (∫ z, ∑ j, f j z ∂RingHaar.uniform) = ∑ j, ∫ z, f j z ∂RingHaar.uniform :=
  integral_finset_sum _ fun j _ =>
    (c j).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

end ClockNetwork.Cloning
