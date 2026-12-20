import Formal.ClockBentMaximumEven

/-!
A common bound for every delay and all even frequency perturbations. Taking the old regular delay gives a uniform quadratic bound on the optimized loss.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}
variable {η : ℝ}


theorem stable (r : ℕ) (u : EvenShift F η) (s : ℝ) :
    (1-(η*s)^2/2)*contrast (localClock d) (band d r) s ≤ contrast F (band d r) s := by
  rw [reduced,reduced]
  have z : (∑ i : Fin d, ∑ j : Fin d, contribution r F s i.rev j.rev) =
      ∑ i, ∑ j, contribution r F s i j := by
    have k (i : Fin d) : (∑ j : Fin d, contribution r F s i j.rev) =
        ∑ j, contribution r F s i j := Equiv.sum_comp Fin.revPerm (contribution r F s i)
    simp_rw [k]
    exact Equiv.sum_comp Fin.revPerm (fun i => ∑ j, contribution r F s i j)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [← mul_assoc,two_mul (∑ i, ∑ j, contribution r F s i j),← z]
  conv_rhs => lhs; rw [z]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => combined r u s i j

theorem symmetric (d D : ℕ) : EvenShift (Freq d D) (QuadraticLadder.size d D) := by
  refine ⟨fun i => (bow i:ℝ)/D,fun _ => rfl,?_,?_⟩
  · intro i
    dsimp only
    rw [show bow i.rev = bow i by
      rw [bow,bow,Fin.val_rev,Nat.cast_sub i.isLt]
      push_cast
      ring]
  intro i j
  obtain ⟨a,b⟩ := QuadraticLadder.between i
  obtain ⟨c,e⟩ := QuadraticLadder.between j
  rw [QuadraticLadder.size,← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ D)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast abs_le.mpr (show -(QuadraticLadder.radius d:ℤ) ≤ bow i-bow j ∧
    bow i-bow j ≤ QuadraticLadder.radius d by omega)

def error (d D m : ℕ) := (QuadraticLadder.size d D * (π/m))^2 / 2

theorem lower (p : 0 < r) (q : 0 < m) (h : d = r*m) (D : ℕ) :
    BandMaximum.rate r m - (BandMaximum.rate r m - 1/2)*error d D m ≤
      guarantee d r D (π/m) := by
  have a := stable r (symmetric d D) (π/m)
  rw [BandMaximum.attains p q h] at a
  rw [guarantee,error,BandMaximum.rate]
  linarith only [a]

end ClockNetwork.BentMaximum
