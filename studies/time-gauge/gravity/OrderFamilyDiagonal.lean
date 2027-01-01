import OrderFamilyLeading

/-! # The triangular action modulo higher powers -/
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

scoped notation "U[" b "]" => act (Theory.op b 1)

theorem Pure.coefficient (h : Pure S n l p) :
    readout (leading B) 1 p =
      view (act scalarK p + mu S n l • p + slope S • shift S.α p) := by
  funext j z
  change (leading B (1*sigma z) (p j)).val z =
    (((act scalarK p + mu S n l • p + slope S • shift S.α p) j):Wave).val z
  rw [unit_action B (h.atIndex j),weight_affine,Pi.add_apply,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,act_at,shift_at,w_add,w_add,w_smul,w_smul,w_smul]
  ring

theorem Small.trim {x y z : E} (h : Small S n (x-(y+z))) (e : Small S n z) :
    Small S n (x-y) := by
  have k : x-(y+z)+z = x-y := by abel
  exact k ▸ h.add e

theorem Block.leading_mod {v : E} (h : Block S n p) (N : R) (b : Block S n (q+v))
    (g : readout (Family.leading B) N p = view (q+v)) (a : v ∈ S.null) :
    Small S (n+2) (act (B.op N) p - q) :=
  Small.trim (S := S) (n := n+2) (x := act (B.op N) p) (y := q) (z := v)
    (h.leading N b g) (.discard a)

theorem Pure.equation (h : Pure S n l p) :
    Small S (n+2) (act (B.op 1) p - (act scalarK p + mu S n l • p)) := by
  have k : Block S n (act scalarK p + mu S n l • p + slope S • shift S.α p) :=
    (h.kinetic.block.add (h.block.scale (mu S n l))).add (h.index.block.scale (slope S))
  have b : slope S • shift S.α p ∈ S.null := S.null.smul_mem _ ⟨_,h.mem,rfl⟩
  exact h.block.leading_mod (q := act scalarK p + mu S n l • p) 1 k h.coefficient b

theorem Block.descend (h : Block S n p) :
    ∃ v, Block S n v ∧ Small S (n+2) (act (B.op 1) p - v) := by
  refine h.split (M := fun x => ∃ v, Block S n v ∧ Small S (n+2) (act (B.op 1) x - v)) ?_ ?_ ?_
  · exact ⟨0,Block.zero,by rw [map_zero,sub_zero]; exact Small.zero⟩
  · rintro x y ⟨v,hv,u⟩ ⟨w,hw,b⟩
    exact ⟨_,hv.add hw,by rw [map_add,add_sub_add_comm]; exact u.add b⟩
  · exact fun i x e => ⟨_,e.kinetic.block.add (e.block.scale _),e.equation⟩

theorem Pure.induction {M : E → Prop} (h : Pure S n l p) (zero : M 0)
    (step : ∀ i v, Pure S n i v → M (act scalarK v) → M v) : M p := by
  suffices u : ∀ r : ℕ, ∀ i v, i < (r:ℤ) → Pure S n i v → M v from
    u (l.toNat+1) l p (by omega) h
  intro r
  induction r with
  | zero =>
    intro i v hi hv
    rw [hv.vanish (by omega)]
    exact zero
  | succ r ih =>
    intro i v hi hv
    exact step i v hv (ih (i-2) _ (by omega) hv.kinetic)

#print axioms Pure.equation
#print axioms Block.descend
#print axioms Pure.induction
end Family
end Order

end ADM.Quantum.Response
