import GowdyPhysicalShift

/-! # The closed translation-invariant Hilbert space -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Position₂ Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000

def fixed : Submodule ℂ Sector where
  carrier := {x | ∀ δ : ℝ, shift δ x = x}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy δ := by rw [map_add,hx δ,hy δ]
  smul_mem' c _ hx δ := by rw [map_smul,hx δ]

theorem mem_fixed (x : Sector) : x ∈ fixed ↔ ∀ δ : ℝ, shift δ x = x := Iff.rfl

theorem fixed_closed : IsClosed (fixed : Set Sector) := by
  change IsClosed {x : Sector | ∀ δ : ℝ, shift δ x = x}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun δ => isClosed_eq (shift δ).continuous continuous_id

instance fixed_complete : CompleteSpace fixed := fixed_closed.completeSpace_coe

def vacuum : fixed := ⟨vacuumKet,shift_vacuum⟩

theorem vacuum_val : vacuum.val = vacuumKet := rfl

theorem vacuum_unit : ‖vacuum‖ = 1 := unit

theorem vacuum_ne_zero : vacuum ≠ 0 := norm_ne_zero_iff.mp (by rw [vacuum_unit]; exact one_ne_zero)

theorem project_mem {s : Set Config} (hs : MeasurableSet s)
    (hi : ∀ δ, turn (angles δ) ⁻¹' s = s) (x : fixed) :
    project hs x.val ∈ fixed := fun δ =>
  invariant_event (angles δ) (rotation_restricted _) hs (hi δ) _ (x.property δ)

theorem amplitudes_mem {a : Set (ℕ → ℝ)} (ha : MeasurableSet a) (x : fixed) :
    project (ha.preimage amplitudes_measurable) x.val ∈ fixed := fun δ =>
  amplitudes_event (angles δ) (rotation_restricted _) ha _ (x.property δ)

#print axioms fixed_closed
#print axioms fixed_complete
#print axioms vacuum_unit
#print axioms project_mem
#print axioms amplitudes_mem
end ADM.Gowdy.Physical
