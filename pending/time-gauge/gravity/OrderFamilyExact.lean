import OrderFamilyFixed

/-! # Choosing invariant representatives grade by grade -/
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

inductive Exact (S : Sector B) (n : ℤ) : E → Prop
  | zero : Exact S n 0
  | term {k : ℤ} {p : E} (d : n ≤ k) (h : Piece S k p) : Exact S n p
  | add {p q : E} (h : Exact S n p) (e : Exact S n q) : Exact S n (p+q)

theorem Exact.small (h : Exact S n p) : Small S n p := by
  induction h with
  | zero => exact Small.zero
  | term d e => exact Small.term d e.toBlock
  | add _ _ a b => exact a.add b

theorem Exact.symmetry (h : Exact S n p) : p ∈ fixed := by
  induction h with
  | zero => exact fixed.zero_mem
  | term _ e => exact e.symmetry
  | add _ _ a b => exact fixed.add_mem a b

theorem Exact.scale (h : Exact S n p) (a : ℂ) : Exact S n (a • p) := by
  induction h with
  | zero => rw [smul_zero]; exact zero
  | term d e => exact term d (e.scale a)
  | add _ _ u v => rw [smul_add]; exact u.add v

theorem Exact.sub (h : Exact S n p) (e : Exact S n q) : Exact S n (p-q) := by
  rw [show p-q = p + (-1:ℂ) • q by module]
  exact h.add (e.scale _)

theorem Exact.split (h : Exact S n p) : ∃ v, Piece S n v ∧ Exact S (n+1) (p-v) := by
  induction h with
  | zero => exact ⟨0,Piece.zero,by rw [sub_zero]; exact zero⟩
  | @term k p d g =>
    rcases d.eq_or_lt with rfl|h'
    · exact ⟨p,g,by rw [sub_self]; exact zero⟩
    · exact ⟨0,Piece.zero,by rw [sub_zero]; exact term (by omega : n+1 ≤ k) g⟩
  | add _ _ u v =>
    obtain ⟨x,hx,h⟩ := u
    obtain ⟨y,hy,k⟩ := v
    exact ⟨_,hx.add hy,by rw [add_sub_add_comm]; exact h.add k⟩

theorem Exact.pick (h : Exact S k p) (d : k ≤ n) (e : Small S n p) :
    ∃ v, Piece S n v ∧ Small S (n+1) (p-v) := by
  induction k, d using Int.le_induction_down generalizing p with
  | base =>
    obtain ⟨v,hv,a⟩ := h.split
    exact ⟨_,hv,a.small⟩
  | pred j hj ih =>
    obtain ⟨x,hx,a⟩ := h.split
    rw [sub_add_cancel] at a
    have t : Small S j x := by
      simpa only [sub_sub_cancel] using (e.weaken hj).sub a.small
    have b : x ∈ S.null := hx.separated t (by omega)
    have skip : Small S n x := Small.discard b
    obtain ⟨y,hy,u⟩ := ih a (e.sub skip)
    rw [sub_right_comm] at u
    exact ⟨y,hy,by simpa only [sub_add_cancel] using u.add (.discard b)⟩

theorem Piece.uniform (h : Piece S n p) (d : k ≤ n) :
    Exact S k (act (B.op 1) p) := by
  refine (sweep_flow S.base).split view faithful ((S.space ⊓ finite) ⊓ fixed)
    (fun v a => ⟨⟨S.scale 1 v a.1.1,sweep_finite _ _ a.1.2⟩,fixed_sweep _ _ a.2⟩)
    ⟨⟨S.normal _ h.mem,finite_op B _ h.poly⟩,fixed_normal B h.symmetry⟩
    (full_spectrum B 1 h.eigen) Exact.zero (fun a b => a.add b) ?_
  exact fun i hi v e t => Exact.term (d.trans hi) ⟨⟨e.1.1,e.1.2,t⟩,e.2⟩

theorem Exact.uniform (h : Exact S n p) : Exact S n (act (B.op 1) p) := by
  induction h with
  | zero => rw [map_zero]; exact zero
  | term d e => exact e.uniform d
  | add _ _ a b => rw [map_add]; exact a.add b

#print axioms Exact.split
#print axioms Exact.pick
#print axioms Piece.uniform
#print axioms Exact.uniform
end Family
end Order

end ADM.Quantum.Response
