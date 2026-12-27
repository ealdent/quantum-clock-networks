import Formal.ClockScheduleGapCoherence

/-!
Free the dates entirely. The only phase information used by a shifted band state is the given local frequency difference times its chosen date.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}
open QuadraticLadder (left)
variable {L : ℕ}
open TickLimit (Readings sumState)
open QuadraticLadder (diagonalMass)
variable {Z : Type} [Fintype Z] {ρ : Mat Z} {U : I → Mat Z}


def dates (r : ℕ) (G : Fin d → ℝ) (τ : Fin m → ℝ) (x : Fin m) :=
  ExchangeRead.shifted (ExchangeRead.localFreq G) (band d r) (τ x)

theorem readings (p : 0 < r) (q : 0 < m) (h : d = r*m) (G : Fin d → ℝ) (τ : Fin m → ℝ) :
    Readings (band d r) (dates r G τ) :=
  TickLimit.shift_list (BandClock.source p (BandMaximum.threshold p q h).1)
    (fun x => ExchangeRead.phase (ExchangeRead.localFreq G) (τ x)) (fun _ _ => ToneRead.unit _)

theorem shifted (r : ℕ) (G : Fin d → ℝ) (τ : Fin m → ℝ) (i j : Fin d) :
    sumState (dates r G τ) (i,i) (j,j) = gram (phases G τ) i j * band d r (i,i) (j,j) := by
  rw [sumState,gram,Matrix.sum_apply,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  change ExchangeRead.shifted _ _ _ _ _ = relative (phases G τ) i j k * _
  rw [ExchangeRead.entry,diff]
  rfl

theorem row (p : 0 < r) (q : 0 < m) (h : d = r*m) (G : Fin d → ℝ)
    (τ : Fin m → ℝ) (i j : Fin d) :
    (if i.val%m = j.val%m then 0 else ‖gram (phases G τ) i j‖^2) ≤
      (d:ℝ)^4 * off (dates r G τ) (i,i) (j,j) := by
  split
  · exact mul_nonneg (by positivity) (pos _ _ _)
  next e =>
    have z : (i,i) ≠ (j,j) := fun v => e (by rw [show i = j from congrArg Prod.fst v])
    rw [off,if_neg z,shifted,norm_mul,mul_pow,mul_left_comm]
    exact le_mul_of_one_le_right (sq_nonneg _) (weight p q h e)

theorem transfer (p : 0 < r) (q : 0 < m) (h : d = r*m) (G : Fin d → ℝ)
    (τ : Fin m → ℝ) :
    outside (phases G τ) ≤ (d:ℝ)^4 * TickLimit.cross (dates r G τ) := by
  have a := readings p q h G τ
  rw [cross a (by rw [Fintype.card_fin];exact (BandMaximum.threshold p q h).2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subset _) (pow_nonneg (Nat.cast_nonneg _) 4))
  simp only [outside,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => row p q h G τ i j

end ClockNetwork.ScheduleGap
