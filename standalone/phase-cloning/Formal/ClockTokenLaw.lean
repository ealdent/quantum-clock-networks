import Formal.ClockTokenEnergy
import Formal.ClockResponse

/-!
Replacing any or all local rules preserves the same sample space of
particle positions and receipt patterns. One common uniform law serves
all policy choices, including the joint choices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V]

def CountRule (t : V) (x : Word G B) := ∀ i, x i ≠ none → Rule t x i

omit [Fintype V] in
theorem count_rule_iff {C : Type} {t : V} {x : Word G B} {y : Word G C}
    (e : Same x y) : CountRule t x ↔ CountRule t y := by
  have r (i : V) : Rule t x i ↔ Rule t y i := by
    unfold Rule
    by_cases h : i = t
    · rw [if_pos h,if_pos h]
      exact forall_congr' fun j => not_iff_not.mp (e.2 i j)
    rw [if_neg h,if_neg h]
    exact existsUnique_congr (fun j => e.2 i j)
  simp only [CountRule,e.1,r]

abbrev Pattern (G : SimpleGraph V) := Good (fixed G)

variable (track : Track G) (f : Policy G B)
include track

def picture (track : Track G) (f : Policy G B) (v : Good f) : Diagram G univ :=
  forget f univ ⟨v.val.2,v.property.built track⟩

theorem picture_same (v : Good f) : Same v.val.2 (picture track f v).val :=
  let u : Clean f univ := ⟨v.val.2,v.property.built track⟩
  ⟨fun i => (forget_on u i).symm,fun i j => (forget_sees u i j).symm⟩

def skeleton (track : Track G) (f : Policy G B) (v : Good f) : Pattern G :=
  ⟨(v.val.1,(picture track f v).val), (picture track f v).property.honest,
    (count_rule_iff (picture_same track f v)).mp v.property.count⟩

def diagram (track : Track G) (z : Pattern G) : Diagram G univ :=
  ⟨z.val.2,z.property.built track⟩

def answer (track : Track G) (f : Policy G B) (z : Pattern G) : Good f :=
  ⟨(z.val.1,decode f (diagram track z)), (decode_clean _ _).honest,
    (count_rule_iff (decode_shape f (diagram track z))).mpr z.property.count⟩

def refit (track : Track G) (f : Policy G B) : Good f ≃ Pattern G where
  toFun := skeleton track f
  invFun := answer track f
  left_inv v := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    have e : diagram track (skeleton track f v) = picture track f v := rfl
    change decode f (diagram track (skeleton track f v)) = v.val.2
    rw [e,decode,picture,Equiv.symm_apply_apply]
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    have e : picture track f (answer track f z) = diagram track z :=
      (forget f univ).apply_symm_apply _
    exact congrArg Subtype.val e

theorem response_same (g : Policy G B) (z : Pattern G) :
    Same (answer track f z).val.2 (answer track g z).val.2 :=
  common_pattern f g (diagram track z)

variable [Fintype B]

omit track in
theorem count_congr {C : Type} [Fintype C] (g : Policy G C) (e : Good f ≃ Good g) :
    count f = count g := Fintype.card_congr e

theorem count_independent : count f = count (fixed G) :=
  count_congr f (fixed G) (refit track f)

theorem sample (P : State G B → Prop) :
    chance f P =
      ((∑ z : Pattern G, if P (answer track f z).val then 1 else 0 : ℕ) : ℝ) / count (fixed G) := by
  rw [counting,count_independent track f]
  congr 2
  exact Fintype.sum_equiv (refit track f) _ _ (fun z => by
    have h : answer track f (refit track f z) = z := (refit track f).symm_apply_apply z
    rw [h])

end ClockNetwork.Token
