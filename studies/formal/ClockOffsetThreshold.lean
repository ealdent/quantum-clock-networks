import Formal.ClockOffsetCrossover

/-!
Sharp physical threshold for the two-source clock.
An additive saving of (d-1) times the ring splitting
is possible and its entire cost is one pinned mode.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (φ ψ : Source d) (a : ℝ)

def unique_target := selects (left P d) (right P d) φ ψ (deviceEnergy G d) a (Register.total d δ)
def rates (ortho : Bool) :=
  spectrumTest (left P d) (right P d) φ ψ (deviceEnergy G d) a ortho
def critical (d : ℕ) (δ : ℝ) (q : Profile) := (↑(d-1):ℝ)*δ / q.level

variable (h : weight φ = 1) (k : weight ψ = 1)
variable (s : SymmetricOp G) (f : Selection.Lower G 1) (u : 0 < δ)
variable (hd : 2 ≤ d) (ha : 0 ≤ a) (q : Profile)
include h k s f u hd ha

theorem transition :
    IsLeast (rates P φ ψ a false) (min (Register.total d δ) (floorEnergy d + a*q.level)) ∧
    IsLeast (rates P φ ψ a true) (floorEnergy d + a*q.level) ∧
    (unique_target P φ ψ a ↔ critical d δ q < a) := by
  have l : Selection.Lower (deviceEnergy G d) (floorEnergy d) :=
    lower_first _ _ (Selection.lower_pair _ _ (lower_copies G (d-1) f))
  have w := conserves P s d
  have v := vacuum_energy P d
  have m := vacuum_mass P d
  have o := vacuum_orth P s u hd
  refine ⟨ground_minimum _ _ φ ψ _ a w l ha h k q _ m v o,
    orth_minimum _ _ φ ψ _ a w l ha h k q _ m v o,?_⟩
  rw [unique_target,crossover _ _ _ _ _ _ w l ha h k q _ m v o,critical,div_lt_iff₀ q.positive,
    ← gain,sub_lt_iff_lt_add',add_comm (floorEnergy d)]

omit s f u in
theorem physical {n r : ℕ} [NeZero n] [NeZero r] [Fact (2 < n)] (e : (n:ZMod r) ≠ 0) :
    unique_target (standing e) φ ψ a ↔ critical d (spacing n) q < a :=
  (transition (standing e) φ ψ a h k ring_sym (Selection.floor e) spacing_pos hd ha q).2.2

end ClockNetwork.Offset
