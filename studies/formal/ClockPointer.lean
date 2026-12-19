import Formal.ClockSiteScale

/-!
Make each lab's choice and outcome into a local register of the
stationary system. A register can record a choice even when its
outcome remains blank. The controlled flip is unitary on arbitrary
states of the pointer, including all wrong reports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

abbrev Label := Bool × Option Bool
abbrev Vector (X : Type) := X → ℂ
abbrev Joint (X : Type) := Label → Label → Vector X
abbrev Settings (X : Type) [Fintype X] := Bool → Test X

def flip (i : Label) := (i.1, i.2.map Bool.not)

@[simp] theorem undo (i : Label) : flip (flip i) = i := by
  rcases i with ⟨k,_|j⟩
  · rfl
  cases j <;> rfl

theorem involution : Function.Involutive flip := undo

variable (A : Test X) (u v : Vector X)
def mix (u v : Vector X) := yes A u + no A v

theorem roundtrip : mix A (mix A u v) (mix A v u) = u := by
  have e := (branches A u).2
  have t := (branches A v).2
  have p : yes A (mix A u v) = yes A u := by
    have k : A.act (mix A u v) = yes A u - no A v := by
      rw [mix,map_add,e.1,t.2,sub_eq_add_neg]
    funext x
    rw [yes,k]
    simp only [mix,Pi.add_apply,Pi.sub_apply]
    ring
  have q : no A (mix A v u) = no A u := by
    have k : A.act (mix A v u) = yes A v - no A u := by
      rw [mix,map_add,t.1,e.2,sub_eq_add_neg]
    funext x
    rw [no,k]
    simp only [mix,Pi.add_apply,Pi.sub_apply]
    ring
  rw [mix,p,q,(branches A u).1]

theorem split : weight (mix A u v) = weight (yes A u) + weight (no A v) := by
  have k : A.act (mix A u v) = yes A u - no A v := by
    rw [mix,map_add,(branches A u).2.1,(branches A v).2.2,sub_eq_add_neg]
  have d := combine (yes A u) (no A v)
  rw [← k,preserves] at d
  unfold mix at d ⊢
  linarith

variable (F : Settings X) (w : Label → Vector X)
def gate (i : Label) := mix (F i.1) (w i) (w (flip i))

theorem reversible : gate F (gate F w) = w := by
  funext i
  simp only [gate,undo]
  exact roundtrip _ _ _

theorem isometry : ∑ i, weight (gate F w i) = ∑ i, weight (w i) := by
  have h := Equiv.sum_comp involution.toPerm (fun i => weight (no (F i.1) (w i)))
  have d : (∑ i, weight (no (F i.1) (w (flip i)))) = ∑ i, weight (no (F i.1) (w i)) := h
  simp only [gate,split,sum_add_distrib,d]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (conserved _ _).1

theorem linear (b c : ℂ) (z : Label → Vector X) :
    gate F (fun i => b • w i - c • z i) =
      fun i => b • gate F w i - c • gate F z i := by
  funext i x
  simp only [gate,mix,yes,no,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

end ClockNetwork.Notebook
