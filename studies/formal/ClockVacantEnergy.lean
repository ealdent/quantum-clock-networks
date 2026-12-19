import Formal.ClockLayerFit

/-!
If every blank amplitude vanishes and all occupied words are legal,
no slide contributes. This is an equality for the full Hamiltonian,
including the terms which act on faulty configurations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Wall
variable {B : Type} [Fintype B] (f : Policy (graph n) B)
variable (e : (n:ZMod q) ≠ 0) (u : Space n q B → ℂ)
    (h : ∀ z, ¬ Legal f z → u z = 0)
    (b : ∀ r : Index n q, u (atIndex r (blank _ _)) = 0)
include e h b

omit [NeZero q] [Fintype B] in
theorem same_origin (r s : Index n q) (x y : Word (graph n) B) :
    Laplacian.edge (Bond f) u (atIndex r x) (atIndex s y) =
      if s = r then Laplacian.edge (arm f r.1) (fun j => u (atIndex r j)) x y else 0 := by
  by_cases k : s = r
  · subst s; simp [Laplacian.edge,coordinates e,no_loop]
  rw [if_neg k,Laplacian.edge]
  split
  next a =>
    by_cases v : Legal f (atIndex r x)
    · rcases (coordinates e ..).mp a with ⟨w,_⟩|⟨_,rfl,o,_⟩
      · exact (k w.symm).elim
      rw [((at_iff f e _ _).mp v).unbound (track n) o,b,b,sub_self,map_zero]
    rw [h _ v,h _ (fun w => v (a.symm.preserves w)),sub_self,map_zero]
  rfl

theorem write_only :
    Wall.energy f u = ∑ r : Index n q, within f (strip u r.2) r.1 := by
  have z (a) : offset f a * Complex.normSq (u a) = 0 := by
    by_cases v : Legal f a
    · rw [(exact_min f e _).mpr v,zero_mul]
    simp [h _ v]
  simp only [Wall.energy,Laplacian.energy,z,sum_const_zero,zero_add]
  rw [sum_rows e]
  · rw [sum_div]
    refine sum_congr rfl fun r _ => ?_
    have g (x) : (∑ z, Laplacian.edge (Bond f) u (atIndex r x) z) =
        ∑ s : Index n q, ∑ y, Laplacian.edge (Bond f) u (atIndex r x) (atIndex s y) := by
      refine sum_rows e _ fun z k => ?_
      rw [Laplacian.edge,if_neg (fun v => k (v.single.mp (in_fiber e _ _)))]
    simp only [g,same_origin f e u h b]
    rw [within]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_eq_single r]
    · simp only [if_true]
      rfl
    · intro i _ l
      simp [l]
    simp
  intro a k
  have v : ¬ Legal f a := fun ⟨t,d,_⟩ => k ⟨t,d⟩
  refine sum_eq_zero fun y _ => ?_
  rw [Laplacian.edge]
  split
  next m => rw [h _ v,h _ (fun w => v (m.symm.preserves w)),sub_self,map_zero]
  rfl

end ClockNetwork.Layer
