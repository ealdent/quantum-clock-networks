import Formal.ClockOffsetThreshold
import Formal.ClockFrontier

/-!
Use the triangular indexing of legal writes for the
same shape space that defines the clock frequency.
The blank occurs once, independently of its degree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Token Circle
abbrev Tile (n : ℕ) := Option (Circle.Gap n)
variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def tile : Tile n → Shape n
  | none => Resonance.start n
  | some g => ⟨word 0 (Layer.transpose g), word_valid ..⟩

theorem tile_inj : Function.Injective (tile (n:=n)) := by
  rintro (_|g) (_|k) h
  · rfl
  · exact (word_ne_blank (0:ZMod n) (Layer.transpose k) (congrArg Subtype.val h.symm)).elim
  · exact (word_ne_blank (0:ZMod n) (Layer.transpose g) (congrArg Subtype.val h)).elim
  have e : Layer.transpose g = Layer.transpose k :=
    word_inj (0:ZMod n) (congrArg Subtype.val h)
  exact congrArg some <| by rw [← Layer.twice g,e,Layer.twice]

theorem tiles (n : ℕ) [NeZero n] [Fact (2 < n)] :
    Fintype.card (Tile n) = Fintype.card (Shape n) := by
  apply Nat.cast_injective (R:=ℝ)
  change ((Fintype.card (Option (Gap n)) : ℕ):ℝ) = _
  rw [Resonance.size,Fintype.card_option,gap_count,Circle.multiplicity,Nat.cast_add,Nat.cast_one]

def layout (n : ℕ) [NeZero n] [Fact (2 < n)] : Tile n ≃ Shape n :=
  Equiv.ofBijective tile ((Fintype.bijective_iff_injective_and_card _).mpr ⟨tile_inj,tiles n⟩)

theorem at_level (g : Gap n) :
    (tile (some g)).val = Layer.rowAt (0:ZMod n) (hi g) (lo g) := by
  rw [Layer.rowAt,dif_pos ⟨(margins g).2,(margins g).1⟩]
  rfl

theorem tile_eq (p : Tile n) {k i : ℕ} (a : k < n) (b : i < k) :
    (tile p).val = Layer.rowAt (0:ZMod n) k i ↔ p = some ⟨⟨k,a⟩,⟨i,b⟩⟩ := by
  rw [← show (tile (some (⟨⟨k,a⟩,⟨i,b⟩⟩:Gap n))).val = Layer.rowAt (0:ZMod n) k i from
    at_level _,Subtype.val_inj,tile_inj.eq_iff]

end ClockNetwork.Offset
