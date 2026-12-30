import OrderTensorMetric
import OrderFamilyLifted

/-! # Choosing exact representatives in the scalar-stationary subspace -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

open Family

def stationary : Submodule ℂ Family.E where
  carrier := {p | ∀ j, p j ∈ safe}
  zero_mem' := fun _ => safe.zero_mem
  add_mem' := fun u v j => safe.add_mem (u j) (v j)
  smul_mem' := fun b _ u j => safe.smul_mem b (u j)

def restricted (B : Theory) : Sector B where
  start := 0
  step := 0
  α := 0
  offset := 0
  balance := by simp
  space := stationary
  index := fun p h j => safe.smul_mem _ (h j)
  scale := fun t p h j => safe.smul_mem _ (safe_pre t (h j))
  scalar := fun s p h j => safe_rho s (h j)
  normal := fun N p h j => safe_normal B N (h j)
  spatial := fun X p h j => safe_D X (h j)
  kinetic := fun p h j => safe_scalarK (h j)

variable {B : Theory} {p : Family.E} {n : ℤ}

theorem restricted_pure (B : Theory) : Family.Pure (restricted B) 0 0 (constantWave seed) :=
  ⟨fun _ => safe_seed,(ground_pure B seed_joint).atIndex⟩

theorem restricted_holds (B : Theory) : Holds (restricted B) 2 (constantWave seed) := by
  have b := (restricted_pure B).block
  refine ⟨.term le_rfl ⟨b,fun _ X => D_seed X⟩,fun N => ?_⟩
  have e : readout (Family.leading B) N (constantWave seed) = view 0 := by
    funext j z
    change (limitNormal B.c B.m (N*sigma z) seed).val z = 0
    rw [vacuum]
    rfl
  have r := b.leading N Block.zero e
  rwa [sub_zero,zero_add] at r

theorem loosen (h : Block (restricted B) n p) : Block (Family.ground B) n p :=
  ⟨Submodule.mem_top,h.poly,h.eigen⟩

theorem loosen_null {p : Family.E} (h : p ∈ (restricted B).null) : p ∈ (Family.ground B).null := by
  obtain ⟨q,_,rfl⟩ := h
  exact ⟨q,Submodule.mem_top,rfl⟩

theorem loosen_small (h : Family.Small (restricted B) n p) : Family.Small (Family.ground B) n p := by
  induction h with
  | discard h => exact .discard (loosen_null h)
  | term d e => exact .term d (loosen e)
  | add _ _ a b => exact a.add b

theorem loosen_exact (h : Exact (restricted B) n p) : Exact (Family.ground B) n p := by
  induction h with
  | zero => exact .zero
  | term d e => exact .term d ⟨loosen e.toBlock,e.symmetry⟩
  | add _ _ a b => exact a.add b

theorem loosen_series {f : ℕ → Family.E} (h : Family.Series (restricted B) p f) :
    Family.Series (Family.ground B) p f where
  origin := h.origin
  solves i := ⟨loosen_exact (h.solves i).terms,fun N => loosen_small ((h.solves i).error N)⟩
  step i := ⟨loosen (h.step i).toBlock,(h.step i).symmetry⟩

#print axioms restricted
#print axioms restricted_holds
#print axioms loosen_series

end TensorSeries
end Order

end ADM.Quantum.Response
