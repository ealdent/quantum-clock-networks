import Formal.ClockCompactGridLog

/-!
For quadratically growing ladders the least precision has order r log d plus log of the inverse tolerance. Take the minimum over all admissible grids, not just the constructed family.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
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

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}


open Real

def Least (d r : ℕ) (η : ℝ) (D : ℕ) :=
  Supports d r η D ∧ ∀ m, Supports d r η m → D ≤ m

theorem order (p : 6 ≤ r) (u : r^2 ≤ d) (a : η ∈ Set.Ioc 0 1) :
    ∃ D, Least d r η D ∧ price d r η < 5*log (D:ℝ) ∧
      log (D:ℝ) ≤ log 4 + 2*price d r η := by
  have q : r < d := lt_of_lt_of_le (by nlinarith : r < r^2) u
  obtain ⟨D,t,b⟩ := minimum (by omega) q a.1
  exact ⟨D,t,below p u a.1 t.1,above (by omega) a t.1.1 b⟩

theorem bits (p : 6 ≤ r) (u : r^2 ≤ d) (a : η ∈ Set.Ioc 0 1) :
    ∃ D, Least d r η D ∧
      r * logb 2 d + logb 2 (1/η) < 5*logb 2 D ∧
      logb 2 D ≤ 2 + 2*(r * logb 2 d + logb 2 (1/η)) := by
  obtain ⟨D,t,b,c⟩ := order p u a
  have h : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  rw [h] at c
  have v := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨D,t,?_,?_⟩
  · simp only [logb,← mul_div_assoc,← add_div]
    exact (div_lt_div_iff_of_pos_right v).mpr b
  simp only [logb,← mul_div_assoc,← add_div]
  rw [div_le_iff₀ v,add_mul,div_mul_cancel₀ _ v.ne']
  exact c

theorem growing (p : 6 ≤ r) (a : η ∈ Set.Ioc 0 1) :
    1 - 1/(r:ℝ) < BandRead.rate (BandRead.lengthFor r) r ∧
    ∃ D, Least (BandRead.lengthFor r) r η D ∧
      price (BandRead.lengthFor r) r η < 5*log (D:ℝ) ∧
      log (D:ℝ) ≤ log 4 + 2*price (BandRead.lengthFor r) r η :=
  ⟨BandRead.growing (by omega),order p (by unfold BandRead.lengthFor;omega) a⟩

end ClockNetwork.CompactGrid
