import Formal.ClockOrderResult

/-!
A nonzero overlap witnesses coherence specifically between opposite
orders. It vanishes even for vectors coherent across different occupied
sets, colors and sites, if no edge appears in both directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate
variable (S : Split n) (u : Wave n q)

def Compatible := ∀ z y, u z ≠ 0 → u y ≠ 0 →
  ∀ i j, sees z.2 i j → ¬sees y.2 j i

theorem opposite (e : (n:ZMod q) ≠ 0) {z : StateSpace n q}
    (a : Wall.Legal (fixed (graph n)) z) (b : live (reverse S (z,false))) :
    ∃ i j, sees z.2 i j ∧ sees (reverse S (z,false)).1.2 j i := by
  obtain ⟨t,k,v⟩ := a
  have h : z.1 = Wall.texture t (z.1 t) := Wall.recover z.1 t fun j p => by
    rw [← Wall.mem_walls,k,mem_singleton]; exact p
  have d : z = (Wall.texture t (z.1 t),z.2) := Prod.ext h rfl
  have m : z.2 (go (S.side t) t) ≠ none :=
    (live_turn (S:=S) e _ v).mp (d ▸ b)
  refine ⟨go (S.side t) t,t,root_leads v m,?_⟩
  have u : reverse S (z,false) =
      ((moved (S.side t) t (z.1 t),turned (S.side t) t z.2),false) :=
    (congrArg (fun y => reverse S (y,false)) d).trans (exchange _ e v rfl m)
  rw [u]
  exact (flipped _ _ _ _ _ (awake v m) m (.inl ⟨rfl,rfl⟩)).mpr (fun k => k (v.empty _))

variable [NeZero q] (e : (n : ZMod q) ≠ 0)
include e
theorem classical_order (a : clean u) (d : Compatible u) :
    overlap S (attach u) = 0 := by
  rw [interference]
  apply sum_eq_zero
  intro z _
  by_cases b : u z = 0
  · rw [b,map_zero,zero_mul,Complex.zero_re]
  have k : Wall.Legal (fixed (graph n)) z := by by_contra r; exact b (a _ r)
  have c : attach u (reverse S (z,false)) = 0 := by
    by_cases l : live (reverse S (z,false))
    · obtain ⟨i,j,r,s⟩ := opposite S e k l
      rw [attach,if_pos l.1]
      exact not_not.mp (fun n => d _ _ b n _ _ r s)
    exact dead _ _ l a
  rw [c,mul_zero,Complex.zero_re]

theorem mixture {L : Type} [Fintype L] (f : L → Wave n q)
    (a : ∀ l, clean (f l)) (d : ∀ l, Compatible (f l)) :
    (∑ l, overlap S (attach (f l))) = 0 :=
  sum_eq_zero fun l _ => classical_order _ _ e (a l) (d l)

end ClockNetwork.OrderBell
