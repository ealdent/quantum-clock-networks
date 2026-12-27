import Formal.ClockCyclicReadShift

/-!
At fixed dimension d=rm, every distribution on the first r Fourier modes realizes the cyclic contrast and has pairwise orthogonal calibrated ticks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}


theorem slices (h : d = r*m) {i j : Fin m} (e : i ≠ j) (w : Fin r → ℝ) :
    slice d w i.val * slice d w j.val = 0 := by
  rw [slice,slice,sum_mul]
  refine sum_eq_zero fun a _ => ?_
  rw [mul_sum]
  refine sum_eq_zero fun b _ => ?_
  have t : i.val*r+a.val ≠ j.val*r+b.val := by
    rcases lt_or_gt_of_ne e with k|k
    · exact distinct k a b
    exact (distinct k b a).symm
  have y := BandClock.orthogonal (inside h i a) (inside h j b)
  rw [if_neg t] at y
  rw [Matrix.smul_mul,Matrix.mul_smul,BinaryStates.orthogonal y,smul_zero,smul_zero]

theorem ticks (p : 0 < r) (q : 0 < m) (h : d = r*m) (w : Fin r → ℝ) :
    ExchangeLimit.Ticks m (localClock d) (source d w) (π/m) := by
  intro i j e
  rw [ExchangeLimit.date,ExchangeLimit.date,shifted_source p q h,
    shifted_source p q h,slices h e]

theorem returns (d m : ℕ) (q : 0 < m) (ρ : Mat (Site d)) :
    shifted (localClock d) ρ (2*m*(π/m)) = ρ := by
  apply (ExchangeLimit.periodic m (localClock d) ρ _).mp
  intro i j _
  change sin ((m:ℝ)*(((i.1.val:ℝ)-j.1.val)*(π/m))) = 0
  rw [show (m:ℝ)*(((i.1.val:ℝ)-j.1.val)*(π/m)) =
    ((i.1.val:ℝ)-j.1.val)*π by field_simp,
    ← Int.cast_natCast i.1.val,← Int.cast_natCast j.1.val,← Int.cast_sub,sin_int_mul_pi]

theorem attains (p : 0 < r) (q : 0 < m) (h : d = r*m) (g : Law w) :
    ExchangeRead.contrast (localClock d) (source d w) (π/m) =
      squareMass w * PhaseCircle.constant m := by
  have l := (BandMaximum.threshold p q h).1
  rw [← purity_source (p.trans_le l) l]
  exact (sharp (state (p.trans_le l) l g) q (returns d m q _)).mpr (ticks p q h w)

end ClockNetwork.CyclicRead
