import Formal.ClockBand48Factors

/-!
The three taps on the 48-level grid are 1, cos(π/24) and cos(π/12).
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


theorem step : BandClock.tick 48 = π/24 := by
  rw [BandClock.tick]
  norm_num
  ring

theorem keys :
    BandFilter.key 48 (0:Fin 3) = 1 ∧ BandFilter.key 48 (1:Fin 3) = small ∧
    BandFilter.key 48 (2:Fin 3) = large := by
  norm_num [BandFilter.key,BandFilter.arc,step,small,large]
  congr 1
  ring

theorem factorization (h : ‖z‖ = 1) :
    Complex.normSq (BandFilter.filterValue 48 3 z) = product small large z.re := by
  rw [BandFilter.split,Fin.prod_univ_three,keys.1,keys.2.1,keys.2.2]
  simp only [map_mul,factor h,product,mul_pow]

theorem difference (k l : Fin 3) :
    BandRead.gain 48 k l = product small large (cos (((l.val:ℝ)-k.val)*(π/24))) := by
  rw [BandRead.gain,factorization (BandFilter.unit _ _ _),BandFilter.ratio,
    BandClock.root,step,ToneRead.power,ToneRead.power,ToneRead.conj_spin,
    ← ToneRead.add,(ToneRead.components _).1,sub_mul,sub_eq_add_neg]

theorem unchanged : product small large 1 = 1 := by
  obtain ⟨a,b⟩ := nonneg
  have eq (x : ℝ) (p : 0 ≤ x) : ratio x 1 = 1 := by
    rw [ratio,add_comm x,div_self (by positivity : 1+x ≠ 0)]
  rw [product,eq _ zero_le_one,eq _ a,eq _ b]
  norm_num

end ClockNetwork.Band48
