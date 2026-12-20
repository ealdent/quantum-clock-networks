import Formal.ClockEpochPeriodRoots

/-!
Dephasing by a finite menu of origins gives exactly the same entries as projection onto equal frequencies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EpochPeriod
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandDetune ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s c : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {d r D m n : ℕ} {A B : Fin d → ℝ} {η : ℝ}
variable {i j : Z} {M : Operator (Z × Z)}


theorem average {u : J → ℝ} (v : Epoch.Removes F u) (ρ : Mat Z) (T : Operator Z) :
    ∑ k, BinaryStates.probability T (shifted F ρ (u k)) =
    (Fintype.card J:ℝ) * BinaryStates.probability T (Epoch.pinch F ρ) := by
  let g := fun k => ExchangeRead.phase F (u k)
  change ∑ k, BinaryStates.probability T (rotate (g k) ρ) = _
  rw [ExchangeRead.average,Epoch.total,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : F y = F x
  · have e := ExchangeRead.same (g:=g) (fun _ => Epoch.unit _ _) y x (fun _ => by
      simp only [g,ExchangeRead.phase,a])
    rw [Epoch.pinch,if_pos a,e,mul_left_comm,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
    rfl
  have z : multiplier g y x = 0 := v y x a
  rw [Epoch.pinch,if_neg a,z,zero_mul,mul_zero,mul_zero,Complex.zero_re,mul_zero]

theorem best_bound {u : J → ℝ} (v : Epoch.Removes F u)
    (h : ρ.IsHermitian) {T : Operator Z} (b : Effect T) :
    ∑ k, BinaryStates.probability T (shifted F ρ (u k)) ≤
    (Fintype.card J:ℝ)*Epoch.peak F h := by
  rw [average v]
  exact mul_le_mul_of_nonneg_left ((BinarySign.optimal (Epoch.herm F h)).2.2 T b)
    (Nat.cast_nonneg _)

end ClockNetwork.EpochPeriod
