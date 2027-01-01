import OrderFamilySolve

/-! # Extending a correction to every local Hamiltonian constraint -/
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

structure Holds (S : Sector B) (n : ℤ) (p : E) : Prop where
  terms : Exact S 0 p
  error : ∀ N, Small S n (act (B.op N) p)

/-- The shift in the normal-normal bracket depends on the metric.
We use actual spatial invariance of every integer representative. -/
theorem Holds.raise (h : Holds S n p) (hn : 0 < n) (u : Small S (n+1) (U[B] p)) :
    Holds S (n+1) p := by
  refine ⟨h.terms,fun N => (h.error N).improve hn ?_⟩
  rw [fixed_compatible B h.terms.symmetry 1 N]
  exact u.normal N

theorem Holds.local_iff (h : Holds S n p) (hn : 0 < n) (d : n ≤ k) :
    Holds S k p ↔ Small S k (U[B] p) := by
  refine ⟨fun e => e.error 1,?_⟩
  induction k, d using Int.le_induction with
  | base => exact fun _ => h
  | succ k hk ih =>
    intro e
    exact (ih (e.weaken (by omega))).raise (by omega) e

theorem Holds.correct (h : Holds S n p) (hn : 0 < n) (v : Piece S n q) :
    Holds S n (p-q) := by
  refine ⟨h.terms.sub (.term hn.le v),fun N => ?_⟩
  rw [map_sub]
  exact (h.error N).sub (v.normal N)

theorem Holds.lift (h : Holds S n p) (hn : 0 < n) :
    ∃ v, Piece S n (p-v) ∧ Holds S (n+1) v := by
  obtain ⟨v,hv,e⟩ := h.terms.uniform.solve hn.le hn (h.error 1)
  refine ⟨p-v,by rw [sub_sub_cancel]; exact hv,(h.correct hn hv).raise hn ?_⟩
  rw [map_sub]
  exact e

#print axioms Holds.raise
#print axioms Holds.local_iff
#print axioms Holds.correct
#print axioms Holds.lift
end Family
end Order

end ADM.Quantum.Response
