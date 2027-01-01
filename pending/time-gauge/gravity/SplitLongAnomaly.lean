import SplitLongPhase
import SplitTranslationCharge
import SplitAxialRate

/-! # The spatial Poisson bracket detects the mean longitudinal momentum -/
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

open AxialData
variable {k : ℤ}

def cosineShift (k : ℤ) (δ : ℝ) := long (cosProfile k δ)
def sineShift (k : ℤ) (δ : ℝ) := long (cosProfile k (δ - Real.pi/2))
def factor (n : ℕ) (k : ℤ) := 2 * (symbol n k)^2 * Real.sin (8 * k * mesh n)
def flux (z : Raw n) := mean n (fun x => momentumAt z x 0 0)

def anomaly (z : Raw n) (k : ℤ) (δ : ℝ) :=
  poisson ((spatial (cosineShift k δ)).grid n) ((spatial (sineShift k δ)).grid n) z

theorem anomaly_eq (hz : Flat z) (k : ℤ) (δ : ℝ) :
    anomaly z k δ = flux z * factor n k := by
  rw [anomaly,cosineShift,sineShift,bracket hz
    (AxialData.mode k δ |>.grid n) (AxialData.mode k _ |>.grid n)]
  change mean n (fun x => momentumAt z x 0 0 *
      (response (cosMode n k δ) (sinMode n k δ) x - response (sinMode n k δ) (cosMode n k δ) x)) = _
  simp only [site_charge,flux,mean_eq,factor,←Finset.sum_mul,mul_assoc]

theorem factor_ne (hk : Nonalias n k) (hn : Odd (n+1)) : factor n k ≠ 0 := by
  have he : Nonalias n (8*k) := by
    rw [Nonalias,← mul_assoc,show (2:ℤ)*8 = 16 by norm_num]
    exact TranslationCharge.not_resonant hk hn
  have hh := (Dispersion.nonalias_iff _ _).mp he
  rw [Int.cast_mul,Int.cast_ofNat] at hh
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (div_ne_zero ((Dispersion.nonalias_iff _ _).mp hk) (mesh_pos n).ne'))) hh

#print axioms anomaly_eq
#print axioms factor_ne

end ADM.Split.AxialLie
