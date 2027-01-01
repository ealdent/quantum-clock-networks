import OrderFamilyDiagonal
import OrderFamilyEliminate

/-! # Positive grades have no normal zero modes -/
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

theorem erase_identity (x y z : E) {a : ℂ} (ha : a ≠ 0) :
    x - a⁻¹ • y = (-a⁻¹) • (y - (z + a • x)) + (-a⁻¹) • z := by
  calc
    _ = a⁻¹ • (a • x) - a⁻¹ • y := by rw [inv_smul_smul₀ ha]
    _ = _ := by module

theorem Pure.kill (h : Pure S n l p) (hn : 0 < n) :
    ∃ xs, Small S (n+2) (cascade U[B] xs p) := by
  refine h.induction (M := fun v => ∃ xs, Small S (n+2) (cascade U[B] xs v))
    ⟨[],by rw [map_zero]; exact Small.zero⟩ ?_
  rintro i v e ⟨xs,hx⟩
  refine ⟨(mu S n i)⁻¹ :: xs,?_⟩
  rw [cascade_at,erase_identity v _ (act scalarK v) (weight_nonzero S hn i),
    map_add,map_smul,map_smul]
  exact ((e.equation.cascade xs).scale _).add (hx.scale _)

theorem Block.kill (h : Block S n p) (hn : 0 < n) :
    ∃ xs, Small S (n+2) (cascade U[B] xs p) := by
  refine h.split (M := fun v => ∃ xs, Small S (n+2) (cascade U[B] xs v))
    ⟨[],by rw [map_zero]; exact Small.zero⟩ ?_ (fun _ _ g => g.kill hn)
  rintro x y ⟨xs,hx⟩ ⟨ys,hy⟩
  refine ⟨xs ++ ys,?_⟩
  rw [map_add,append,append,commute _ xs ys y]
  exact (hx.cascade ys).add (hy.cascade xs)

theorem restore (h : Small S n (U[B] p)) (xs : List ℂ) :
    Small S n (cascade U[B] xs p) → Small S n p := by
  induction xs with
  | nil => exact fun a => a
  | cons a xs ih =>
    intro e
    rw [peel,←commute_U] at e
    apply ih
    simpa only [sub_add_cancel] using e.add ((h.cascade xs).scale a)

theorem Block.injective (h : Block S n p) (hn : 0 < n)
    (e : Small S (n+1) (U[B] p)) : p ∈ S.null := by
  obtain ⟨xs,u⟩ := h.kill hn
  exact h.separated (restore e xs (u.weaken (by omega))) (by omega)

theorem Small.improve (h : Small S n p) (hn : 0 < n)
    (e : Small S (n+1) (U[B] p)) : Small S (n+1) p := by
  obtain ⟨v,hv,k⟩ := h.split
  have u := e.sub (k.normal 1)
  rw [map_sub,sub_sub_cancel] at u
  simpa only [sub_add_cancel] using k.add (discard (hv.injective hn u))

#print axioms Pure.kill
#print axioms Block.kill
#print axioms Block.injective
#print axioms Small.improve
end Family
end Order

end ADM.Quantum.Response
