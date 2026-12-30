import OrderFamilyRay
import ExpandingExponential

/-! # Stability of all residual estimates under any fixed string of constraints -/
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

theorem Block.spatial (h : Block S n p) (X : Vec R) : Block S n (act (D X) p) := by
  refine h.split (M := fun v => Block S n (act (D X) v)) ?_ ?_ ?_
  · change Block S n (act (D X) 0)
    rw [map_zero]; exact Block.zero
  · intro x y a b
    rw [map_add]
    exact a.add b
  · intro i v e
    have g : Pure S n i (act (D X) v) := ⟨S.spatial X e.mem,fun j => (e.atIndex j).spatial X⟩
    exact g.block

theorem Small.spatial (h : Small S n p) (X : Vec R) : Small S n (act (D X) p) := by
  induction h with
  | discard e => exact discard (S.preserves_null (S.spatial X) e)
  | term d e => exact term d (e.spatial X)
  | add _ _ a b => rw [map_add]; exact a.add b

def Generator (B : Theory) (A : Op) :=
  (∃ N, A = H B.u B.Λ N) ∨ (∃ X, A = D X)
scoped notation "frameOf[" b "]" => frame (Theory.c b) (Theory.a b) (Theory.m b)

theorem change_spatial (B : Theory) (X : Vec R) : frameOf[B] (D X) = D X := by
  have v : br (D X) (mult metric.v) = 0 := D_volume_mult X
  simp only [frame,tilt,v,static_curvature X,static_square X,
    left_zero,smul_zero,add_zero]

theorem Small.apply_generator (h : Small S n p) {A : Op} (e : Generator B A) :
    Small S n (act (frameOf[B] A) p) := by
  rcases e with ⟨N,rfl⟩|⟨X,rfl⟩
  · rw [← Theory.op]; exact h.normal N
  · rw [change_spatial]; exact h.spatial X

theorem Holds.apply_generator (h : Holds S n p) {A : Op} (e : Generator B A) :
    Small S n (act (frameOf[B] A) p) := by
  rcases e with ⟨N,rfl⟩|⟨X,rfl⟩
  · rw [← Theory.op]; exact h.error N
  · rw [change_spatial]
    have u : act (D X) p = 0 := funext fun j => h.terms.symmetry j X
    rw [u]; exact Small.zero

theorem act_prod (A C : Op) (p : E) : act (A*C) p = act A (act C p) := rfl

theorem Holds.words (h : Holds S n p) {xs : List Op} (ne : xs ≠ [])
    (e : ∀ A ∈ xs, Generator B A) : Small S n (act (Taylor.run frameOf[B] xs) p) := by
  suffices aux : ∀ ys : List Op, (∀ A ∈ ys, Generator B A) → ∀ C : Op,
      (∀ v, Small S n v → Small S n (act C v)) → (ys = [] → Small S n (act C p)) →
      Small S n (act (ys.foldl (fun L X => L * frameOf[B] X) C) p) from
    aux xs e 1 (fun _ b => b) (fun y => (ne y).elim)
  intro ys
  induction ys with
  | nil => exact fun _ _ _ k => k rfl
  | cons A ys ih =>
    intro he C a _
    have g := he A List.mem_cons_self
    apply ih (fun T hT => he T (List.mem_cons_of_mem A hT))
    · intro v hv
      rw [act_prod]
      exact a _ (hv.apply_generator g)
    · intro _
      rw [act_prod]
      exact a _ (h.apply_generator g)

#print axioms Small.spatial
#print axioms change_spatial
#print axioms Holds.apply_generator
#print axioms Holds.words
end Family
end Order

end ADM.Quantum.Response
