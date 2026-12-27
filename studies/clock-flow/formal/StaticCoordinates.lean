import ClockFlow.StaticStates

/-! Encode a Hermitian trace-one matrix by one real coordinate per ordered pair except one diagonal position. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}
variable {P : G → Operator I}
open scoped Matrix.Norms.L2Operator
open scoped ComplexConjugate

abbrev Slots (o : I) := {q : I × I // q≠(o,o)}

def beforeEq (i j : I) := Fintype.equivFin I i ≤ Fintype.equivFin I j

open Classical in
def entry (X : Operator I) (i j : I) :=
  if beforeEq i j then (X i j).re else (X i j).im

def encode (o : I) : Operator I →L[ℝ] (Slots o → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X u => entry X u.1.1 u.1.2
      map_add' := fun X Y => by
        funext u
        simp only [Pi.add_apply,entry,Matrix.add_apply,Complex.add_re,Complex.add_im]
        split <;> rfl
      map_smul' := fun a X => by
        funext u
        simp only [entry,Pi.smul_apply,Matrix.smul_apply,Complex.smul_re,Complex.smul_im,
          RingHom.id_apply]
        split <;> rfl }

theorem count (o : I) : finrank ℝ (Slots o → ℝ)+1=Fintype.card I^2 := by
  haveI : Nonempty I := ⟨o⟩
  unfold Slots
  rw [finrank_pi,Fintype.card_subtype_compl (fun q => q=(o,o)),Fintype.card_subtype_eq,
    Nat.sub_add_cancel (Fintype.card_pos (α:=I × I)),Fintype.card_prod,pow_two]

omit [Fintype I] [DecidableEq I] in
theorem exchange (h : X.IsHermitian) (i j : I) : X j i=conj (X i j) := by
  have m := congrFun (congrFun h.eq j) i
  exact m.symm

omit [DecidableEq I] in
theorem read_off (x : X.IsHermitian) (y : Y.IsHermitian) {i j : I}
    (z : i≠j) (a : entry X i j=entry Y i j) (b : entry X j i=entry Y j i) :
    X i j=Y i j := by
  have k : Fintype.equivFin I i≠Fintype.equivFin I j := (Fintype.equivFin I).injective.ne z
  rw [entry,entry] at a b
  rw [exchange x i j,exchange y i j,Complex.conj_im,Complex.conj_im,
    Complex.conj_re,Complex.conj_re] at b
  rcases k.lt_or_gt with h|h
  · rw [if_pos (show beforeEq i j from h.le),if_pos (show beforeEq i j from h.le)] at a
    rw [if_neg (show ¬beforeEq j i from not_le.mpr h),if_neg
      (show ¬beforeEq j i from not_le.mpr h)] at b
    exact Complex.ext a (neg_injective b)
  rw [if_pos (show beforeEq j i from h.le),if_pos (show beforeEq j i from h.le)] at b
  rw [if_neg (show ¬beforeEq i j from not_le.mpr h),if_neg
    (show ¬beforeEq i j from not_le.mpr h)] at a
  exact Complex.ext b a

end ClockFlow.StaticTest
