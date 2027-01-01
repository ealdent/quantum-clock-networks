import SplitLongBracket
import SplitDispWaveShift

/-! # The antisymmetric longitudinal response is constant site by site -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

open Real Dispersion

def symbol (n : ℕ) (k : ℤ) := sin (k * mesh n) / mesh n

theorem first_cos (n : ℕ) (k : ℤ) (δ : ℝ) :
    gridDiff n 0 r1 (cosMode n k δ) = (-symbol n k) • sinMode n k δ := by
  rw [symbol,←r1_h]
  exact diff_cos n k δ r1

theorem first_sin (n : ℕ) (k : ℤ) (δ : ℝ) :
    gridDiff n 0 r1 (sinMode n k δ) = symbol n k • cosMode n k δ := by
  rw [symbol,←r1_h]
  exact diff_sin n k δ r1

theorem displacement (n : ℕ) : offset n (eight.steps n) 0 = 8 * mesh n := by
  simp [offset,eight,Near.fixed,mul_comm]

theorem rotation (n : ℕ) (k : ℤ) (δ : ℝ) (x : Cell n) :
    let U := cosMode n k δ
    let V := sinMode n k δ
    U x * V (movedSite x) - V x * U (movedSite x) = sin (8 * k * mesh n) := by
  dsimp only [movedSite]
  rw [sinMode_shift, cosMode_shift, displacement, show (k:ℝ) * (8 * mesh n) = 8 * k * mesh n by ring]
  have h : sinMode n k δ x ^ 2 + cosMode n k δ x ^ 2 = 1 := by
    rw [sinMode_apply,cosMode_apply,Real.sin_sq_add_cos_sq]
  linear_combination sin (8 * k * mesh n) * h

theorem site_charge (n : ℕ) (k : ℤ) (δ : ℝ) (x : Cell n) :
    response (cosMode n k δ) (sinMode n k δ) x -
      response (sinMode n k δ) (cosMode n k δ) x =
      2 * (symbol n k)^2 * sin (8 * k * mesh n) := by
  simp only [response,first_cos,first_sin,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [← rotation n k δ x]
  ring

#print axioms first_cos
#print axioms first_sin
#print axioms displacement
#print axioms rotation
#print axioms site_charge

end ADM.Split.AxialLie
