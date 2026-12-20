import Formal.ClockLampFilterGain

/-!
Fourteen positive diagonal weights per filter. Each
row has a separate real gain bound. All comparisons
are rational, including the two off-diagonal entries.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

def diag : Fin 3 → Fin 14 → ℕ :=
  ![![196850,657860,1054100,1264920,1419860,1611630,1798320,
      1798320,1611630,1419860,1264920,1054100,657860,196850],
    ![446880,266000,566200,372400,617120,297920,310080,
      310080,297920,617120,372400,566200,266000,446880],
    ![328440,421820,350980,367885,681835,665735,400085,
      400085,665735,681835,367885,350980,421820,328440]]

def price (m : Fin 3) (k : Fin 14) : ℝ := (diag m k : ℝ)/10^7

def gain : Fin 3 → ℝ := ![127/100,76/100,803/1000]

theorem re (m k) : (coefficient m k).re = ((weights m k).1:ℝ)/10^12 := by
  simp [coefficient,frac,value,Q]
  ring

theorem im (m k) : (coefficient m k).im = ((weights m k).2:ℝ)/10^12 := by
  simp [coefficient,frac,value,Q]
  ring

theorem positive (m k) : 0 < price m k := by
  have d : ∀ m k, 0 < diag m k := by decide
  exact div_pos (by exact_mod_cast d m k) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem sum_price (m) : ∑ k, price m k ≤ (gain m)^2 := by
  fin_cases m <;> norm_num [price,gain,diag,Fin.sum_univ_succ]

end ClockNetwork.LampFilter
