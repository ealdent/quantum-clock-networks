import GowdyVolumeProp

/-! # A finite cyclic spatial regulator for the two wave pairs

The lattice covers one period of length 2π. The inputs p and M are
momentum densities. A rotor supplying integrated site momenta divides
them by the spacing. The fields up and down represent the two weights
exp(q) and exp(−q). Only their inverse relation is imposed abstractly.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def spacing (N : ℕ) := (2*Real.pi) / (N:ℝ)

theorem spacing_pos (N : ℕ) [NeZero N] : 0 < spacing N := by
  have h := NeZero.pos N
  unfold spacing
  positivity

structure Lattice (N : ℕ) [NeZero N] (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  q : ZMod N → E →L[ℂ] E
  p : ZMod N → E →L[ℂ] E
  ψ : ZMod N → E →L[ℂ] E
  M : ZMod N → E →L[ℂ] E
  up : ZMod N → E →L[ℂ] E
  down : ZMod N → E →L[ℂ] E
  turn : Op E
  period : ∀ x, (turn^[N]) x = x
  p_sa : ∀ i, IsSelfAdjoint (p i)
  up_down : ∀ i x, up i (down i x) = x
  q_turn : ∀ i x, turn (q i x) = q (i+1) (turn x)
  p_turn : ∀ i x, turn (p i x) = p (i+1) (turn x)
  ψ_turn : ∀ i x, turn (ψ i x) = ψ (i+1) (turn x)
  M_turn : ∀ i x, turn (M i x) = M (i+1) (turn x)
  up_turn : ∀ i x, turn (up i x) = up (i+1) (turn x)
  down_turn : ∀ i x, turn (down i x) = down (i+1) (turn x)

variable {N : ℕ} [NeZero N] (A : Lattice N E)

def fixed : Submodule ℂ E where
  carrier := {x | A.turn x = x}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [map_add,hx,hy]
  smul_mem' c _ hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [map_smul,hx]

theorem mem_fixed (x : E) : x ∈ fixed A ↔ A.turn x = x := Iff.rfl

theorem fixed_closed : IsClosed (fixed A : Set E) :=
  isClosed_eq A.turn.continuous continuous_id

instance fixed_complete : CompleteSpace (fixed A) := (fixed_closed A).completeSpace_coe

#print axioms spacing
#print axioms spacing_pos
#print axioms Lattice
#print axioms fixed
#print axioms mem_fixed
#print axioms fixed_closed
#print axioms fixed_complete

end ADM.Gowdy.VolumeGraph
