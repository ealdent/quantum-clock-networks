import SliceAdmissibleTorusClass

/-! # Motion of the marked site throughout the spatial torus -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open Torus
variable {Ω : Type} {F : Ω → Frame} {δ : Deck}

def translate (A : Surface) (y : X) : Surface := fun x => A (x + y)

theorem translated (A : Surface) (x y : X) :
    jet (translate A y) x = jet A (x+y) :=
  by unfold jet translate; rw [fderiv_comp_add_right]

def Mobile (S : Set Surface) : Prop := ∀ A ∈ S, ∀ y, translate A y ∈ S

theorem Torus.U.mobile : Mobile (U F δ) := by
  intro A hA y
  refine ⟨hA.1.comp (contDiff_id.add contDiff_const),?_,?_⟩
  · intro i x
    unfold translate
    rw [add_right_comm, hA.2.1 i]
  · intro x
    rw [translated]
    exact hA.2.2 _

theorem Torus.EU.mobile : Mobile (EU F δ) := by
  intro A hA y
  refine ⟨U.mobile A hA.1 y,?_⟩
  obtain ⟨c,hc,h⟩ := hA.2
  refine ⟨c,hc,fun x z => ?_⟩
  simpa only [translate,add_sub_add_right_eq_sub] using h (x+y) (z+y)

variable {S : Set Surface} {ξ η : Ω}

theorem Same.all (he : Same S F ξ η) (hm : Mobile S) (A : Surface) (hA : A ∈ S) (x : X) :
    ((F ξ).g (A x),(F ξ).n (jet A x)) = ((F η).g (A x),(F η).n (jet A x)) := by
  have hh := he _ (hm A hA x)
  rw [translated,zero_add,show translate A x 0 = A x by simp [translate]] at hh
  exact hh

def Covers (S : Set Surface) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, horizontal t ∈ S

theorem Same.metric (he : Same S F ξ η) (hm : Mobile S)
    {I : Set ℝ} (hc : Covers S I) {t : ℝ} (ht : t ∈ I) (x : X) :
    (F ξ).g (t,x) = (F η).g (t,x) :=
  (Prod.mk.inj (he.all hm _ (hc t ht) x)).1

#print axioms translated
#print axioms Torus.U.mobile
#print axioms Torus.EU.mobile
#print axioms Same.all
#print axioms Same.metric

end LocalAction

end ADM.Slice
