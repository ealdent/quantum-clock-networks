import OrderFamilyGap

/-! # Exact spatial invariance before specializing the index -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

def fixed : Submodule ℂ E where
  carrier := {p | ∀ j, Spatial (p j)}
  zero_mem' := fun _ X => map_zero (D X)
  add_mem' := by
    intro p q u v j X
    rw [Pi.add_apply,map_add,u j X,v j X,add_zero]
  smul_mem' := by
    intro b p u j X
    rw [Pi.smul_apply,map_smul,u j X,smul_zero]

theorem fixed_normal (B : Theory) (h : p ∈ fixed) : act (B.op 1) p ∈ fixed := by
  intro j X
  rw [act_at,B.constant,h j X,map_zero]

theorem fixed_sweep (δ : ℕ → ℤ) (t : ℝ) (h : p ∈ fixed) : sweep δ t p ∈ fixed := by
  intro j X
  have a : D X (pre t (p j)) = pre t (D X (p j)) := LinearMap.congr_fun (pre_D t X).symm _
  rw [sweep_at,map_smul,a,h j X,map_zero,smul_zero]

theorem act_pair (A C : Op) (p : E) (h : ∀ j, A (C (p j)) = C (A (p j))) :
    act A (act C p) = act C (act A p) := funext h

theorem fixed_compatible (B : Theory) (h : p ∈ fixed) (N M : R) :
    act (B.op N) (act (B.op M) p) = act (B.op M) (act (B.op N) p) :=
  act_pair _ _ _ (fun j => B.compatible (h j) N M)

structure Piece (S : Sector B) (n : ℤ) (p : E) : Prop extends Block S n p where
  symmetry : p ∈ fixed

theorem Piece.zero : Piece S n 0 := ⟨Block.zero,fixed.zero_mem⟩
theorem Piece.scale (h : Piece S n p) (a : ℂ) : Piece S n (a • p) :=
  ⟨h.toBlock.scale _,fixed.smul_mem _ h.symmetry⟩

theorem Piece.add (h : Piece S n p) (e : Piece S n q) : Piece S n (p+q) :=
  ⟨h.toBlock.add e.toBlock,fixed.add_mem h.symmetry e.symmetry⟩

theorem Piece.sub (h : Piece S n p) (e : Piece S n q) : Piece S n (p-q) :=
  ⟨h.toBlock.sub e.toBlock,fixed.sub_mem h.symmetry e.symmetry⟩

#print axioms fixed_normal
#print axioms fixed_sweep
#print axioms fixed_compatible
end Family
end Order

end ADM.Quantum.Response
