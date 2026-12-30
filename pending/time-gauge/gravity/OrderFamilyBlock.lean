import OrderFamilySector

/-! # Pure relative weights and their scalar components -/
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

structure Block (S : Sector B) (n : ℤ) (p : E) : Prop where
  mem : p ∈ S.space
  poly : p ∈ finite
  eigen : Projection.Eigen (sweep S.base) (-1/3) n p

structure Pure (S : Sector B) (n l : ℤ) (p : E) : Prop where
  mem : p ∈ S.space
  atIndex : ∀ j, Joint (S.base j+n) l (p j)

theorem Pure.block (h : Pure S n l p) : Block S n p :=
  ⟨h.mem,from_spin (i := l) (spin_iff.mpr (fun j => (h.atIndex j).2)),
    sweep_iff.mpr (fun j => (h.atIndex j).1)⟩

theorem Block.zero : Block S n 0 := by
  refine ⟨S.space.zero_mem,finite.zero_mem,fun t => ?_⟩
  rw [map_zero,smul_zero]

theorem Block.add (h : Block S n p) (e : Block S n q) : Block S n (p+q) :=
  ⟨S.space.add_mem h.mem e.mem,finite.add_mem h.poly e.poly,h.eigen.add e.eigen⟩

theorem Block.scale (h : Block S n p) (b : ℂ) : Block S n (b • p) :=
  ⟨S.space.smul_mem _ h.mem,finite.smul_mem _ h.poly,h.eigen.scale b⟩

theorem Block.sub (h : Block S n p) (e : Block S n q) : Block S n (p-q) := by
  rw [show p - q = p + (-1:ℂ) • q by module]
  exact h.add (e.scale _)

def fixedWeight (S : Sector B) (n : ℤ) : Submodule ℂ E where
  carrier := {p | p ∈ S.space ∧ Projection.Eigen (sweep S.base) (-1/3) n p}
  zero_mem' := ⟨S.space.zero_mem,Block.zero.eigen⟩
  add_mem' := fun h k => ⟨S.space.add_mem h.1 k.1,h.2.add k.2⟩
  smul_mem' := fun b _ h => ⟨S.space.smul_mem _ h.1,h.2.scale b⟩

theorem fixed_spin (t : ℝ) (h : p ∈ fixedWeight S n) : spin t p ∈ fixedWeight S n := by
  refine ⟨S.scalar t p h.1,sweep_iff.mpr (fun j => ?_)⟩
  exact (sweep_iff.mp h.2 j).comm (fun u => (rho_pre t u).symm)

theorem Block.split (h : Block S n p) {M : E → Prop}
    (zero : M 0) (add : ∀ {x y}, M x → M y → M (x+y))
    (term : ∀ l v, Pure S n l v → M v) : M p := by
  refine spin_flow.split view faithful (P := fun _ => True) (fixedWeight S n)
    (fun _ k => fixed_spin _ k) (p := p) ⟨h.mem,h.eigen⟩ h.poly zero
    (fun a b => add a b) ?_
  intro l _ v hv he
  exact term l v ⟨hv.1,fun j => ⟨sweep_iff.mp hv.2 j,spin_iff.mp he j⟩⟩

theorem Pure.kinetic (h : Pure S n l p) : Pure S n (l-2) (act scalarK p) :=
  ⟨S.kinetic h.mem,fun j => scalarK_joint (h.atIndex j)⟩

theorem Pure.vanish (h : Pure S n l p) (hl : l < 0) : p = 0 :=
  funext fun j => negative_zero (h.atIndex j).2 hl

#print axioms Pure.block
#print axioms Block.split
#print axioms Pure.kinetic
#print axioms Pure.vanish
end Family
end Order

end ADM.Quantum.Response
