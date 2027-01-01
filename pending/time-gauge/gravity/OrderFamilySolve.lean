import OrderFamilyExact
import OrderFamilyInvert

/-! # An inverse preserving the spatial constraints exactly -/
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

theorem Exact.resolve (h : Exact S n p) (xs : List ℂ)
    (e : Small S k (cascade U[B] xs p)) :
    ∃ v, Exact S n v ∧ Small S k (p - U[B] v) := by
  induction xs generalizing p with
  | nil =>
    refine ⟨0,Exact.zero,?_⟩
    rw [map_zero,sub_zero]
    exact e
  | cons a xs ih =>
    rw [cascade_at] at e
    obtain ⟨v,g,t⟩ := ih (h.sub (h.uniform.scale a)) e
    refine ⟨_,(h.scale a).add g,?_⟩
    rw [map_add,map_smul,←sub_sub]
    exact t

theorem Small.replace {v : E} (e : Small S k (p - U[B] q))
    (u : Small S k (q-v)) : Small S k (p - U[B] v) := by
  have k' := e.add (u.normal 1)
  rw [map_sub,sub_add_sub_cancel] at k'
  exact k'

theorem Piece.solve (h : Piece S n p) (hn : 0 < n) :
    ∃ v, Piece S n v ∧ Small S (n+1) (p - U[B] v) := by
  obtain ⟨xs,t⟩ := h.kill hn
  obtain ⟨v,g,k⟩ := (Exact.term le_rfl h).resolve xs t
  obtain ⟨w,e,u⟩ := g.split
  exact ⟨w,e,(k.weaken (by omega : n+1 ≤ n+2)).replace u.small⟩

theorem Exact.solve (h : Exact S k p) (d : k ≤ n) (hn : 0 < n) (e : Small S n p) :
    ∃ v, Piece S n v ∧ Small S (n+1) (p - U[B] v) := by
  obtain ⟨x,hx,u⟩ := h.pick d e
  obtain ⟨v,hv,k⟩ := hx.solve hn
  exact ⟨v,hv,by simpa only [sub_add_sub_cancel] using u.add k⟩

theorem Piece.unique {r : E} (h : Piece S n p) (k : Piece S n q) (hn : 0 < n)
    (e : Small S (n+1) (r-U[B] p)) (d : Small S (n+1) (r-U[B] q)) :
    p-q ∈ S.null := by
  apply (h.sub k).injective hn
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_left] using d.sub e

#print axioms Exact.resolve
#print axioms Piece.solve
#print axioms Exact.solve
#print axioms Piece.unique
end Family
end Order

end ADM.Quantum.Response
