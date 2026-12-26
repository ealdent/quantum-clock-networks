import Formal.ClockOverlapSymmetry

/-! A local square of possibilities. The two orientations use only
one permitted flag comparison per row, including rows outside the
one-failed-bond sector. No schedule is needed to define either. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident.Ring (Mask)
variable {n : ℕ}

def quarter (i j : Fin n) : Mask n ≃ Mask n where
  toFun a k := decide (k = j) ^^ a (Equiv.swap i j k)
  invFun a k := decide (Equiv.swap i j k = j) ^^ a (Equiv.swap i j k)
  left_inv a := by funext k; simp
  right_inv a := by funext k; simp

theorem rotation (i j : Fin n) : Symmetry (quarter i j) := by
  apply symmetry _ (Equiv.swap i j)
  intro k a
  funext l
  simp only [quarter,Equiv.coe_fn_mk,StillGround.flip,(Equiv.swap i j).injective.eq_iff]
  split <;> simp

theorem sides (i j : Fin n) (ne : i ≠ j) (a : Mask n) :
    (quarter i j a = StillGround.flip i a ∧ (quarter i j).symm a = StillGround.flip j a) ∧
      a i ≠ a j ∨
    (quarter i j a = StillGround.flip j a ∧ (quarter i j).symm a = StillGround.flip i a) ∧
      a i = a j := by
  by_cases t : a i = a j
  · right
    refine ⟨⟨?_,?_⟩,t⟩ <;> funext k
    all_goals
      by_cases x : k = i
      · subst k; simp [quarter,ne,StillGround.flip,t]
      by_cases y : k = j
      · subst k; simp [quarter,ne,Ne.symm ne,StillGround.flip,t]
      simp [quarter,StillGround.flip,Equiv.swap_apply_def,x,y]
  · left
    have b : a i = !a j := by cases e : a i <;> cases p : a j <;> simp [e,p] at t ⊢
    refine ⟨⟨?_,?_⟩,t⟩ <;> funext k
    all_goals
      by_cases x : k = i
      · subst k; simp [quarter,ne,StillGround.flip,b]
      by_cases y : k = j
      · subst k; simp [quarter,ne,Ne.symm ne,StillGround.flip,b]
      simp [quarter,StillGround.flip,Equiv.swap_apply_def,x,y]

def Adjacent (e : Mask n ≃ Mask n) :=
  ∀ x : Word n, ∃ i, lift e x = compareCell (i,none) x

theorem neighbours {i j : Fin n} (ne : i ≠ j) :
    Adjacent (quarter i j) ∧ Adjacent (quarter i j).symm := by
  constructor
  · intro x
    rcases sides i j ne x.flags with ⟨⟨p,_⟩,_⟩|⟨⟨p,_⟩,_⟩
    · exact ⟨i,by simp [lift,compareCell,p]⟩
    · exact ⟨j,by simp [lift,compareCell,p]⟩
  · intro x
    rcases sides i j ne x.flags with ⟨⟨_,p⟩,_⟩|⟨⟨_,p⟩,_⟩
    · exact ⟨j,by simp [lift,compareCell,p]⟩
    · exact ⟨i,by simp [lift,compareCell,p]⟩

end ClockNetwork.Overlap.Wire
