import Formal.ClockOffsetSectors

/-!
Both banks can occupy their lowest states together.
The first ladder descends and the second ascends, so
the pair of indices is d-1 and zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
def lowest (d : ℕ) [NeZero d] := ((d-1:ℕ):ZMod d)
def vacuum (d : ℕ) [NeZero d] : Device d (Bank d X) → ℂ :=
  attach (pairWave ((left P d).vec (lowest d)) ((right P d).vec 0)) (Meter.ket 0)
def floorEnergy (d : ℕ) : ℝ := 2*↑(d-1)

theorem vacuum_energy (d : ℕ) [NeZero d] :
    Eigen (deviceEnergy G d) (floorEnergy d) (vacuum P d) := by
  have b := NeZero.pos d
  have h := pair_energy (copies G (Slots d)) _ _ _ _
    (left_energy (lowest d) P) (right_energy 0 P)
  have e : Register.total d δ - level δ (lowest d) + level δ (0:ZMod d) = floorEnergy d := by
    rw [Register.total,level,level,lowest,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero,
      Nat.cast_zero,floorEnergy]; ring
  rw [e] at h
  exact energy_attach h _

theorem vacuum_mass (d : ℕ) [NeZero d] : weight (vacuum P d) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,vacuum,product_dot,pair_dot,Family.orth,Family.orth,dot_self,ket_unit]
  simp

theorem gain (d : ℕ) (δ : ℝ) :
    Register.total d δ - floorEnergy d = (↑(d-1):ℝ)*δ := by
  rw [Register.total,floorEnergy]
  ring

theorem vacuum_orth (s : SymmetricOp G) (h : 0 < δ) (hd : 2 ≤ d) :
    dot (initialState (left P d) (right P d)) (vacuum P d) = 0 := by
  have f := conserves P s d
  refine Witness.separate (deviceEnergy G d) f.herm _ _ f.init (vacuum_energy P d) ?_
  apply sub_ne_zero.mp
  rw [gain]
  exact (mul_pos (by exact_mod_cast (show 0 < d-1 by omega)) h).ne'

end ClockNetwork.Offset
