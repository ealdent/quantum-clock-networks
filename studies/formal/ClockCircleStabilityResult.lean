import Formal.ClockCircleStabilityQuarter

/-!
Nearly orthogonal calibrated ticks imply a near-optimal two-input sign test. The reverse estimate needs the diagonal threshold, and the coefficient one quarter is sharp already for two dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate
open EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ExchangeLimit (gap mass)
open ExchangeRead (angle contrast)
open TickLimit (sumState cross)
open scoped ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {ρ : Mat Z} {F : Z → ℝ} {s : ℝ}


theorem sufficient (h : State ρ) (p : 2 ≤ m) (F : Z → ℝ) (s : ℝ) :
    4*loss m F ρ s ≤ TickLimit.cross (TickLimit.list m F ρ s) := by
  have y := quarter (a:=ExchangeLimit.gap F s) (w:=ExchangeLimit.mass ρ)
    p (fun _ => sq_nonneg _) (fun k _ _ => ExchangeLimit.moments h F s k)
  rwa [overlaps h,ExchangeLimit.total h,ExchangeLimit.score] at y

theorem both (h : State ρ) (p : 2 ≤ m) (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ)
    (F : Z → ℝ) (s : ℝ) :
    let S := TickLimit.cross (TickLimit.list m F ρ s)
    4*loss m F ρ s ≤ S ∧ S ≤ 30*π*(m:ℝ)^5*loss m F ρ s :=
  ⟨sufficient h p F s,calendar h (by omega) u F s⟩

theorem two : PhaseCircle.constant 2 = 1/2 := by
  norm_num [PhaseCircle.constant,PhaseCircle.half,cot_eq_cos_div_sin,sin_pi_div_four,cos_pi_div_four]

theorem sharp (h : State ρ) (F : Z → ℝ) :
    let S := TickLimit.cross (TickLimit.list 2 F ρ 0)
    0 < S ∧ 4*loss 2 F ρ 0 = S := by
  have w : TickLimit.cross (TickLimit.list 2 F ρ 0) = 2*purity ρ := by
    rw [← overlaps h,excess]
    simp only [PhaseCircle.average,ExchangeLimit.gap,ExchangeRead.angle,mul_zero,
      cos_zero,PhaseCircle.peak,← sum_mul,ExchangeLimit.total h]
    norm_num
    ring
  have a : contrast F ρ 0 = 0 := by
    simp [ExchangeRead.contrast,ExchangeRead.signal,ExchangeRead.angle]
  dsimp only
  rw [w,loss,two,a]
  have q := (ExchangeLimit.scale h).1.trans_le (ExchangeLimit.scale h).2.1
  exact ⟨by positivity,by ring⟩

end ClockNetwork.CircleStability
