import Formal.ClockWallFit

/-!
A trial wave can have an arbitrary complex amplitude at each position
and color. It spreads that amplitude over all valid rows at that pair.
Only blank slides charge this wave energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} (f : Policy (graph n) B)
variable (e : (n:ZMod q) ≠ 0) (w : Index n q → ℂ)

def mode (z : Space n q B) := if Legal f z then w (index z.1) else 0

omit [NeZero q] in
theorem no_charge (x y : Space n q B) (k : ¬ Legal f x) :
    Laplacian.edge (Bond f) (mode f w) x y = 0 := by
  rw [Laplacian.edge]
  split
  next b =>
    have d : ¬ Legal f y := fun v => k (b.symm.preserves v)
    simp [mode,k,d]
  rfl

include e

omit [NeZero q] in
theorem at_iff (r : Index n q) (x : Word (graph n) B) :
    Legal f (atIndex r x) ↔ Valid f r.1 x := by
  simp [Legal,atIndex,put,one _ _ e]

omit [NeZero q] in
theorem placed_mode (r : Index n q) (x : Word (graph n) B) :
    mode f w (atIndex r x) = if Valid f r.1 x then w r else 0 := by
  rw [mode,at_iff f e]
  simp only [atIndex,put,index_at e]

omit [NeZero q] in
theorem mode_edge (r s : Index n q) (x y : Word (graph n) B) :
    Laplacian.edge (Bond f) (mode f w) (atIndex r x) (atIndex s y) =
      if x = blank _ _ ∧ y = blank _ _ then Laplacian.edge adjacent w r s else 0 := by
  by_cases z : x = blank _ _ ∧ y = blank _ _
  · obtain ⟨rfl,rfl⟩ := z
    by_cases k : r = s
    · subst s; simp [Laplacian.edge]
    simp [Laplacian.edge,coordinates e,k,placed_mode f e,valid_blank,blank]
  rw [if_neg z]
  by_cases k : Legal f (atIndex r x)
  · rw [Laplacian.edge]
    split
    next b =>
      have a := b.preserves k
      rw [mode,mode,if_pos k,if_pos a]
      rcases (coordinates e ..).mp b with ⟨rfl,_⟩|⟨_,rfl,t,_⟩
      · simp [atIndex,put]
      have l := ((at_iff f e _ _).mp k).unbound (track n) t
      exact (z ⟨l,l⟩).elim
    rfl
  exact no_charge f w _ _ k

variable [Fintype B]

theorem mode_energy : energy f (mode f w) = kinetic w := by
  have z (a) : offset f a * Complex.normSq (mode f w a) = 0 := by
    by_cases v : Legal f a
    · rw [(exact_min f e _).mpr v,zero_mul]
    simp [mode,v]
  simp only [energy,Laplacian.energy,z,sum_const_zero,zero_add]
  rw [← edge_motion]
  congr 1
  rw [sum_rows e]
  · refine sum_congr rfl fun r _ => ?_
    have g (x) : (∑ b, Laplacian.edge (Bond f) (mode f w) (atIndex r x) b) =
        ∑ s : Index n q, ∑ y, Laplacian.edge (Bond f) (mode f w) (atIndex r x) (atIndex s y) := by
      refine sum_rows e _ fun b k => ?_
      rw [Laplacian.edge,if_neg (fun v => k (v.single.mp (in_fiber e _ _)))]
    simp only [g,mode_edge f e]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single_of_mem (blank (graph n) B) (mem_univ _) (fun x _ d => by simp [d])]
    rw [sum_eq_single_of_mem (blank (graph n) B) (mem_univ _) (fun x _ d => by simp [d])]
    simp
  intro a k
  exact sum_eq_zero fun b _ => no_charge f w a b fun ⟨t,d,_⟩ => k ⟨t,d⟩

end ClockNetwork.Wall
