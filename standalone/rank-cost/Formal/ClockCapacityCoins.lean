import Formal.ClockCapacityEquality

/-!
A contiguous interval remains contiguous after adding a bounded
multiple, if the step is no longer than the original interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

theorem spend {m c k t : ℕ} (h : m ≤ c + k*t) (p : 0 < k)
    (s : t = 0 ∨ k ≤ c+1) :
    ∃ u : Fin (t+1), ∃ v : ℕ, v ≤ c ∧ m = v+k*u.val := by
  by_cases a : k*t ≤ m
  · exact ⟨⟨t,by omega⟩,m-k*t,by omega,(Nat.sub_add_cancel a).symm⟩
  have b := (Nat.div_lt_iff_lt_mul p).2 (by rwa [mul_comm,← not_le] : m < t*k)
  have l : k ≤ c+1 := s.resolve_left (by intro q; simp [q] at a)
  have z := Nat.mod_lt m p
  exact ⟨⟨m/k,by omega⟩,m%k,by omega,(Nat.mod_add_div m k).symm⟩

theorem base {n m : ℕ} (h : m ≤ 13*(n-1)) (p : 0 < n) :
    ∃ a b c d e : Fin n,
      m = 5*(n-1-a.val)+3*(n-1-b.val)+(n-1-c.val)+d.val+3*e.val := by
  let t := n-1
  obtain ⟨a,u,hu,ua⟩ := spend (show m ≤ 8*t+5*t by unfold t;omega)
    (by decide) (by omega)
  obtain ⟨b,v,hv,vb⟩ := spend (show u ≤ 5*t+3*t by omega)
    (by decide) (by omega)
  obtain ⟨e,w,hw,we⟩ := spend (show v ≤ 2*t+3*t by omega)
    (by decide) (by omega)
  obtain ⟨c,d,hd,dc⟩ := spend (show w ≤ t+1*t by omega)
    (by decide) (by omega)
  refine ⟨⟨t-a.val,by omega⟩,⟨t-b.val,by omega⟩,⟨t-c.val,by omega⟩,
    ⟨d,by omega⟩,⟨e.val,by omega⟩,?_⟩
  dsimp only
  omega

end ClockNetwork.Capacity
