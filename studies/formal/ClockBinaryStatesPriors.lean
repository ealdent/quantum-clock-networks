import Formal.ClockBinaryStatesMatrix

/-!
Both labels occur on a single endpoint of any nonzero visible
transition. Strict positivity uses orthogonality of distinct energy
eigenspaces and does not require a lower bound on their separation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}

open Selection
variable (L : Fin n → Link H P)

def allocation (b : Bool) (t : Ticket n) := if t.2.2=b then draw L t else 0
def prior (b : Bool) := ∑ t, allocation L b t

theorem allocation_nn (b : Bool) (t : Ticket n) : 0 ≤ allocation L b t := by
  unfold allocation
  split
  · exact draw_nn L t
  exact le_rfl

theorem priors (q : Sharp P) (p : 0 < n) : prior L false + prior L true = 1 := by
  rw [prior,prior,← sum_add_distrib,← Challenge.total L q p]
  apply sum_congr rfl
  rintro ⟨i,x,b⟩ _
  cases b <;> simp [allocation]

theorem separated (s : SymmetricOp H) (D : Link H P) (h : D.gap ≠ 0) :
    dot D.u D.v = 0 := by
  have a := s D.u D.v
  rw [D.second,D.first,dot_scale_r,dot_scale_l,Complex.conj_ofReal] at a
  have c : (D.gap:ℂ) ≠ 0 := by exact_mod_cast h
  exact (mul_eq_zero.mp (show (D.gap:ℂ)*dot D.u D.v = 0 by
    rw [Link.gap,Complex.ofReal_sub,sub_mul,a,sub_self])).resolve_left c

theorem split_positive (s : SymmetricOp H) (D : Link H P) (h : D.gap ≠ 0) (b : Bool) :
    0 < weight (Challenge.piece P D.v b) := by
  refine lt_of_le_of_ne (weight_nn _) ?_
  intro z
  have v := (weight_zero _).mp z.symm
  apply D.visible
  cases b
  · change D.v - P D.v = 0 at v
    rw [← sub_eq_zero.mp v,separated s D h]
  change P D.v = 0 at v
  simp [v,dot]

theorem prior_pos (s : SymmetricOp H) (p : 0 < n) (g : Storage.independent L)
    (b : Bool) : 0 < prior L b := by
  let i : Fin n := ⟨0,p⟩
  have h : (L i).gap ≠ 0 := by
    intro d
    have z := g (fun j => if j=i then 1 else 0) (by simp [ite_mul,d]) i
    simp at z
  refine sum_pos' (fun t _ => allocation_nn L _ _) ⟨(i,false,b),mem_univ _,?_⟩
  rw [allocation,if_pos rfl,Challenge.draw,Challenge.chance]
  exact div_pos (div_pos (div_pos (split_positive s (L i) h b)
    (weight_pos (L i) false)) (by norm_num)) (Nat.cast_pos.mpr p)

end ClockNetwork.BinaryStates
