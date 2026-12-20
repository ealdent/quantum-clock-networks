import Formal.ClockHiddenBitEmbed

/-!
Every transported cell of this block has exactly the register energy.
The check includes invalid words, where transport is the identity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Spectrum
local notation "A" => Register.left Q d
local notation "B" => Register.right Q d

theorem track_free (p : Choice d) (l : Flags) :
    Eigen (deviceEnergy G d) (Register.total d δ) (track A B p l (initialState A B)) := by
  rw [track]
  split
  next g =>
    rw [intended,answer,if_pos g]
    exact signal_energy Q _ _
  exact signal_energy Q 0 0

theorem sheet_free (l : Flags) :
    Eigen (Stationary.free G d) (Register.total d δ) (sheet A B φ ψ (initialState A B) l) := by
  funext ⟨p,m,z⟩
  let u := sheet A B φ ψ (initialState A B) l
  have x : row u p m = if m = l then inputs φ ψ p • track A B p l (initialState A B) else 0 := by
    ext i
    simp only [row,u,entry]
    split <;> rfl
  change row (liftDevice (deviceEnergy G d) u) p m z =
      ((Register.total d δ:ℂ) • row u p m) z
  rw [Offset.slice,x]
  split
  · rw [map_smul,track_free Q p l,smul_comm]
  rw [map_zero,smul_zero]

theorem embed_free (f : Flags → ℂ) :
    Eigen (Stationary.free G d) (Register.total d δ)
      (embed A B φ ψ (initialState A B) f) := by
  change Eigen _ _ (Spectrum.mode A B φ ψ (initialState A B) f)
  rw [Eigen,Spectrum.mode,map_sum,smul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,sheet_free φ ψ Q i,smul_comm]

end ClockNetwork.HiddenBit
