import ClockFlow.BasisCoexist

/-! Two individually insufficient terms distinguish a conserving exchange
in a stationary system of three levels. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open GroundRelation
open scoped ComplexOrder

namespace Three

abbrev Idx := Fin 3
def loadings : Idx → ℂ := ![3/6,2/6,1/6]
def levels : Unit → Idx → ℂ := fun _ => ![0,0,1]
def left : Operator Idx := !![0,0,1;0,0,0;1,0,0]
def right : Operator Idx := !![0,0,0;0,0,1;0,1,0]
def data (a b : Bool) : Fin 4 → Operator Idx :=
  ![diagonal loadings,charges levels (),if a then left else 0,if b then right else 0]

theorem split (a b : Bool) : distinguishes (data a b) := by
  intro i j n
  refine ⟨0,loadings,rfl,?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [loadings] at *

theorem stationary : density (diagonal loadings) ∧
    Commute (diagonal loadings) (charges levels ()) := by
  constructor
  · constructor
    · apply PosSemidef.diagonal
      intro i; fin_cases i <;> norm_num [loadings,Complex.nonneg_iff,Complex.div_re,Complex.div_im]
    norm_num [loadings,Matrix.trace,Fin.sum_univ_succ]
  apply diagonal_test.mpr
  intro i j h
  by_cases k : i=j
  · rw [k]
  exact (h (diagonal_apply_ne _ k)).elim

theorem linked_pair : permitted (data true true) levels 0 1 := by
  refine ⟨.trans (.edge 2 (j:=2) ?_) (.edge 3 ?_),fun _ => rfl⟩
  · simp [data,left]
  simp [data,right]

theorem separated {a b : Bool} (h : ¬(a=true ∧ b=true)) :
    ¬ linked (data a b) 0 1 := by
  let c : Idx → ℂ := ![0,1,if a then 0 else 1]
  have z : diagonal c ∈ symmetries (data a b) := by
    rintro _ ⟨k,rfl|rfl⟩ <;> apply diagonal_test.mpr <;> intro i j v <;>
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [c,data,left,right,charges,levels] at v ⊢ <;>
      cases a <;> cases b <;> simp_all
  intro p
  have m := graph_symmetry.mp z _ _ p
  simp [c] at m

theorem joint {a b : Bool} :
    moves (data a b) (charges levels) (diagonal loadings) ↔ a=true ∧ b=true := by
  rw [change_diagonal (split _ _)]
  constructor
  · rintro ⟨i,j,g,n⟩
    by_contra r
    have k := g.2 ()
    have t := g.1
    fin_cases i <;> fin_cases j <;> simp [levels] at k n t
    · exact separated r t
    exact separated r t.symm
  rintro ⟨rfl,rfl⟩
  exact ⟨0,1,linked_pair,by norm_num [loadings]⟩

end Three

end ClockFlow.Conserving
