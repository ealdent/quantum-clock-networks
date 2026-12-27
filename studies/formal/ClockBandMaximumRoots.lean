import Formal.ClockTickLimitUneven

/-!
The m residue classes give the doubled phases of a regular d=rm ladder. Equal phases are exactly equal residues.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}


theorem reduce (p : 0 < m) (j : ℕ) :
    BandClock.root m ^ j = BandClock.root m ^ (j % m) := by
  have e := congrArg (fun k => BandClock.root m ^ k) (Nat.mod_add_div j m)
  dsimp only at e
  rw [pow_add,pow_mul,(BandClock.primitive p).pow_eq_one,one_pow,mul_one] at e
  exact e.symm

theorem same (p : 0 < m) (i j : ℕ) :
    BandClock.root m ^ i = BandClock.root m ^ j ↔ i%m = j%m := by
  rw [reduce p i,reduce p j]
  exact ⟨(BandClock.primitive p).pow_inj (Nat.mod_lt _ p) (Nat.mod_lt _ p),
    congrArg (fun n => BandClock.root m ^ n)⟩

theorem band_root (p : 0 < r) (q : 0 < m) (h : d = r*m) (i : Fin d) :
    node i ^ r = BandClock.root m ^ i.val := by
  rw [BandClock.character,BandClock.root,ToneRead.power,BandClock.tick,BandClock.tick,
    show (d:ℝ) = (r:ℝ)*m by exact_mod_cast h]
  congr 1
  field_simp

theorem two (m : ℕ) (p : 0 < m) (i j : ℕ) :
    sin (((i:ℝ)-j)*(π/m)) = 0 ↔ i%m = j%m := by
  rw [← same p,← ExchangeLimit.spin_iff,BandClock.root,ToneRead.power,ToneRead.power,
    BandClock.tick]
  have e : 2*(((i:ℝ)-j)*(π/m)) + (j:ℝ)*(2*π/m) = (i:ℝ)*(2*π/m) := by ring
  have u : spin ((j:ℝ)*(2*π/m)) ≠ 0 := norm_ne_zero_iff.mp (by rw [ToneRead.unit];norm_num)
  rw [← e,ToneRead.add, mul_eq_right₀ u]

end ClockNetwork.BandMaximum
