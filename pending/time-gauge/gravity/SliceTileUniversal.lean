import SliceTileRealization
import SliceTimeTile
import SlicePacket

/-! # A common covariant realization of every continuously differentiable self-adjoint history -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 2400000

def boxes (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Packets H (Packet.Space H) where
  U := Packet.U H
  Z := Packet.ζ H
  κ := Packet.κ
  noFixed := fun _ h => Packet.U_fixed h
  zero := Packet.U_zero
  add := Packet.U_add
  continuous := Packet.U_continuous
  move := Packet.move
  overlap := Packet.overlap
  outside := Packet.outside
  norm_sq := Packet.norm_sq

open TimeTile

variable [CompleteSpace E] {V : ℝ → Op E}

/-- Extract the tile data and the single compact-interval estimate. -/
def temporal (g : TimeTile.Regular G V) : Factors G (Tile E) where
  left := left G V
  right := right G V
  D := (budget g).choose
  price := (budget g).choose_spec.1
  bound := (budget g).choose_spec.2
  first := fun a _ h => (left_continuous g h a).continuousOn
  second := fun a _ h => (right_continuous g h a).continuousOn
  sameL := fun _ _ _ _ h hr ht => same_left g h hr ht
  sameR := fun _ _ _ _ h hr ht => same_right g h hr ht
  both := fun _ _ _ _ h hr ht => cross g h hr ht

abbrev Clouds (E : Type) [NormedAddCommGroup E] :=
  FiberSum.Space Edge (Packet.Space (Tile E))

abbrev Enlarged (E : Type) [NormedAddCommGroup E] := Block.Full E (Clouds E)

def includeState (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →ₗᵢ[ℂ] Enlarged E :=
  Block.J E (Clouds E)

def translation (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    X → Enlarged E →ₗᵢ[ℂ] Enlarged E := shifts E (boxes (Tile E))

def reading (g : TimeTile.Regular G V) := meter (temporal g) (boxes (Tile E))

/-- Every continuously differentiable self-adjoint history has a bounded,
translation-covariant lift at every positive resolution on a compact patch.
The exact local condition is on physical matrix elements of full products. -/
theorem realize (g : TimeTile.Regular G V) :
    ∃ M : ℝ, Realizes (includeState E) (translation E) (reading g) G (1/2) M :=
  meter_realizes (temporal g) (boxes (Tile E))
    (continuous_iff_continuousAt.mpr fun t => (g.deriv t).continuousAt) g.self
#print axioms realize

end Mesh

end ADM.Slice
