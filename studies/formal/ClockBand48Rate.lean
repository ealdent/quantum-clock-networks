import Formal.ClockBand48Gain

/-!
The nine mode pairs have multiplicities three, four and two. Enclose the actual Born probability of the ideal filter by rational endpoints.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Band48
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate
variable {a b c x u v : ℝ} {d r D : ℕ} {k l : Fin r} {z : ℂ}


theorem formula : BandRead.rate 48 3 = score small large := by
  have e : BandRead.edge 48 3 = 7/8 := by norm_num [BandRead.edge]
  have x : cos (2*(π/24)) = large := by rw [show 2*(π/24) = π/12 by ring];rfl
  have y : cos (π/24) = small := rfl
  rw [BandRead.rate,e]
  simp only [Fin.sum_univ_three,difference]
  norm_num [unchanged,neg_mul,cos_neg,x,y,score]
  ring

theorem interval : BandRead.rate 48 3 ∈
    Set.Icc (74013996706/10^11:ℝ) (74013996707/10^11:ℝ) := by
  rw [formula]
  obtain ⟨⟨a,b⟩,⟨c,h⟩⟩ := angles
  have k := monotone (by norm_num) (by norm_num) a c (cos_le_one _) (cos_le_one _)
  have u := monotone nonneg.1 nonneg.2 b h (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num [score,product,ratio]) k,
    le_trans u (by norm_num [score,product,ratio])⟩

end ClockNetwork.Band48
