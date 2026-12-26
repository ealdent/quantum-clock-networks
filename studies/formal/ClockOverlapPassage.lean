import Formal.ClockOverlapSquare
import Formal.ClockResidentPassage

/-! Even recovered labels, both reports' information order and
the whole operator leave opposite proposed successions possible.
The proposed predecessor is an extra hypothesis in these examples. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident
open Resident.Ring (Mask Good bad turn)
variable {n : ℕ} {x : Word n} {i j : Fin n} {e : Mask n ≃ Mask n}

def Learned (e : Mask n ≃ Mask n) (x : Word n) (i : Fin n) :=
  Gain (lift e x).flags x.flags x.data i

/-- The proposed report includes the very same new record. -/
theorem candidate [NeZero n] (e : Mask n ≃ Mask n) (x : Word n) :
    (lift e x).record = view (e x.flags) x.data := readout _

theorem gain (l : x.flags i = true) (d : x.flags j = false)
    (p : e x.flags = StillGround.flip i x.flags) : Learned e x i := by
  have ne : j ≠ i := by rintro rfl; simp [l] at d
  have t : StillGround.flip i x.flags i = false := by simp [StillGround.flip,l]
  have k := (information _ i t x.data).mpr ⟨j,ne,by simp [StillGround.flip,ne,d]⟩
  rw [StillGround.flip_flip] at k
  change Gain (e x.flags) _ _ _
  rw [p]
  exact k

theorem known (l : e x.flags i = true) : ¬ Learned e x i :=
  fun k => k.2.1 ((knows_iff _ _ _).mpr (Or.inl l))

theorem unchanged (x : Word n) (i : Fin n) :
    ¬ Learned (Equiv.refl _) x i := fun k => k.2.1 k.2.2

theorem opposite (l : x.flags i = true) (d : x.flags j = false)
    (p : e x.flags = StillGround.flip i x.flags)
    (q : e.symm x.flags = StillGround.flip j x.flags) :
    Learned e x i ∧ ¬ Learned e.symm x i ∧ ¬ Learned (Equiv.refl _) x i := by
  have ne : i ≠ j := by rintro rfl; simp [l] at d
  exact ⟨gain l d p,known (by rw [q];simp [StillGround.flip,ne,l]),unchanged x i⟩

/-- No promise about the preparation, the number of failed bonds,
an origin, or even uniform inputs is required. -/
theorem square (l : x.flags i = true) (d : x.flags j = false) :
    ∃ T : Mask n ≃ Mask n, Symmetry T ∧ Symmetry T.symm ∧
      Adjacent T ∧ Adjacent T.symm ∧
      Learned T x i ∧ ¬ Learned T.symm x i ∧ ¬ Learned (Equiv.refl _) x i := by
  have ne : i ≠ j := by rintro rfl; simp [l] at d
  obtain ⟨p,q⟩ := ((sides i j ne x.flags).resolve_right
    (fun k => by simpa [l,d] using k.2)).1
  exact ⟨quarter i j,rotation i j,reverse (rotation i j),
    (neighbours ne).1,(neighbours ne).2,opposite l d p q⟩

/-- The old notebook gives the same ambiguity even if both candidate
orders must follow its original one-failed-bond cycle. -/
theorem original [NeZero n] (h : 2 ≤ n) (a : Good x.flags) (inside : bad x.flags 0 = false) :
    ∃ (T : Mask n ≃ Mask n) (i j : Fin n), Ring.Direction T ∧
      Symmetry T ∧ Symmetry T.symm ∧
      lift T x = compareCell (i,none) x ∧ lift T.symm x = compareCell (j,none) x ∧
      Learned T x i ∧ ¬ Learned T.symm x i ∧ ¬ Learned (Equiv.refl _) x i := by
  obtain ⟨T,i,j,t,u,v,p,q⟩ := Ring.two_orders h _ a inside
  obtain ⟨g,l⟩ := (Ring.compare _ _).1.mp u
  obtain ⟨b,d⟩ := (Ring.compare _ _).2.mp v
  rw [Ring.link,if_pos g] at p
  rw [Ring.link,if_pos b] at q
  have s : Symmetry T := by
    rcases t with rfl|rfl
    · exact old_rotation
    · exact reverse old_rotation
  exact ⟨T,i,j,t,s,reverse s,by simp [lift,compareCell,p],by simp [lift,compareCell,q],
    opposite l d p q⟩

end ClockNetwork.Overlap.Wire
