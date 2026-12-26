import Formal.ClockInterveneMenuRecord
import Formal.ClockInterveneFreshLocal
import Formal.ClockInterveneLocalSchedule

/-! A finite list of questions can be implemented by a single conserving detector that reads a neutral program only at the end. The label is included in its output. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
open Decision Decision.Internal Decision.Bridge
variable {J : Type} [Fintype O] [Fintype J]

def item (T : J → Detector A O) (v : J × O) (x y : J × A) :=
  if x.1 = v.1 ∧ y.1 = v.1 then (T v.1).E v.2 x.2 y.2 else 0

def program (T : J → Detector A O) : Detector (J × A) (J × O) where
  E := item T
  pos v := by
    obtain ⟨I,b,f,h⟩ := (T v.1).pos v.2
    refine ⟨I,b,fun x i => if x.1 = v.1 then f x.2 i else 0,?_⟩
    intro x y
    by_cases a : x.1 = v.1 <;> by_cases c : y.1 = v.1 <;>
      simp [item,a,c,h]
  full := by
    funext x y
    have u := congrFun (congrFun (T x.1).full x.2) y.2
    simp only [sum_apply] at u
    rw [Fintype.sum_prod_type,sum_apply,sum_eq_single x.1]
    · rw [sum_apply]
      by_cases e : x.1 = y.1
      · simp only [sum_apply,item,e.symm,and_self,if_true,u]
        simp [diagOne,Prod.ext_iff,e]
      have n : x ≠ y := fun h => e (congrArg Prod.fst h)
      simp [item,Ne.symm e,n,diagOne]
    · intro q _ k
      rw [sum_apply]
      funext z
      simp [sum_apply,item,Ne.symm k]
    · simp

theorem program_fixed {T : J → Detector A O} {L : A → ℝ}
    (h : ∀ j, Bridge.conserving L (T j)) :
    Bridge.conserving (fun x => L x.2) (program T) := by
  intro v x y e
  simp [program,item,h v.1 v.2 x.2 y.2 e]

theorem see [Fintype A] (T : J → Detector A O) (S : Table (J × A)) (j : J) (o : O) :
    (program T).output S (j,o) = (T j).output (fun x y => S (j,x) (j,y)) o := by
  unfold Detector.output weight
  congr 1
  rw [Fintype.sum_prod_type,sum_eq_single j]
  · refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type,sum_eq_single j]
    · simp only [program,item,and_self,if_true]
    · intro w _ e
      simp [program,item,e]
    · simp
  · intro w _ e
    simp [program,item,e]
  · simp

open Renew

def basisFor (J : Type) [Fintype J] := port (Fintype.equivFin J) (fourier (Fintype.card J))

theorem flatFor (J : Type) [Fintype J] : unbiased (basisFor J) := by
  intro k i
  simpa only [Fintype.card_fin] using
    flat (Fintype.card J) (Fintype.equivFin J k) (Fintype.equivFin J i)

theorem frameFor (J : Type) [Fintype J] [Nonempty J] : Frame (basisFor J) := by
  haveI : NeZero (Fintype.card J) := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivFin J
  have g (i j : J) : diagOne i j = diagOne (e i) (e j) := by simp [diagOne]
  constructor
  · intro i j
    rw [g,← (basis _).rows]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  intro i j
  rw [g,← (basis _).cols]
  exact Fintype.sum_equiv e _ _ fun _ => rfl
end Menu

end ClockNetwork.Intervene.Visibility
