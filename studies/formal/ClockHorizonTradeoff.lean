import Formal.ClockHorizonScale

/-!
Along the length-ten-times-rank-squared family the short-window signal beats the long-window ceiling by a gap that tends to one in signed contrast.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


def floorGap (r : ℕ) : ℝ := 1-2/(r:ℝ)-(1/(r:ℝ))^2

theorem lower (p : 0 < r) (u : 2*radius (BandRead.lengthFor r)*r < D) :
    let d := BandRead.lengthFor r
    floorGap r < margin d r D (scale d r D) := by
  obtain ⟨g,k⟩ := controlled p (BandRead.large p) u
  have b := pow_le_pow_left₀ g.1 k 2
  unfold floorGap margin
  rw [show 2/(r:ℝ) = 1/r+1/(r:ℝ) by ring]
  linarith only [b,k,BandRead.growing p]

theorem above (p : 4 ≤ r) (d : ℕ) : bound d r < floorGap r := by
  have a : (4:ℝ) ≤ r := by exact_mod_cast p
  have b : 1/(r:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) a
  have t : (1/(r:ℝ))^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ (by positivity) b _
  rw [QuadraticLadder.bound,floorGap,show 2/(r:ℝ) = 1/r+1/(r:ℝ) by ring]
  linarith only [b,t,(show 0 ≤ 1/(d:ℝ) by positivity)]

theorem signals (p : 0 < r) (u : 2*radius (BandRead.lengthFor r)*r < D)
    (w : |t| ≤ scale (BandRead.lengthFor r) r D) (f : Bool) :
    let d := BandRead.lengthFor r
    let Q := Abstain.answer (BandFilter.reader d r) (Freq d D) (band d r) t BandFilter.delay
    1-2/(r:ℝ) < Q f f ∧ Q (!f) f ≤ (1/(r:ℝ))^2 := by
  have q := BandRead.large p
  obtain ⟨g,k⟩ := controlled p q u
  obtain ⟨_,b,_,z⟩ := early p q (by omega) g w f
  refine ⟨?_,z.trans (pow_le_pow_left₀ g.1 k _)⟩
  rw [show 2/(r:ℝ) = 1/r+1/(r:ℝ) by ring]
  linarith only [b,k,BandRead.growing p]

theorem narrow (p : 0 < r) (u : 2*radius d*r < D) : 2*radius d < D :=
  (Nat.le_mul_of_pos_right _ p).trans_lt u

end ClockNetwork.Horizon
