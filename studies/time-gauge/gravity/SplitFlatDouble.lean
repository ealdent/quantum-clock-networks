import SplitFlatWard

/-! # Two displaced normal variations give a separated quantum matrix element -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

def defect (x y : Cell n) : Repeat.End →ₗ[ℂ] ℂ where
  toFun X := vacuum (Repeat.act (minusP y) (Repeat.act (minusP x) X)) -
    4 * vacuum (test x * (test y * X))
  map_add' X Y := by simp only [map_add,mul_add]; ring
  map_smul' c X := by
    simp only [map_smul,mul_smul_comm,RingHom.id_apply,smul_eq_mul]
    ring

theorem defect_zero (x y : Cell n) (X : Repeat.End) :
    defect x y X = 0 ↔ vacuum (Repeat.act (minusP y) (Repeat.act (minusP x) X)) =
      4 * vacuum (test x * (test y * X)) := sub_eq_zero

theorem defect_swap (x y : Cell n) (X : Repeat.End) : defect x y X = defect y x X := by
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk]
  rw [act_swap (minusP_self y x),←mul_assoc,←mul_assoc,swap_of_zero (test_self y x)]

theorem defect_local (x y : Cell n) (h : x ≠ y) (X : Repeat.End)
    (hq : Repeat.act (test x) X = 0) (hp : Repeat.act (minusP x) X = 0) :
    defect x y X = 0 := by
  rw [defect_zero,hp,map_zero,map_zero,spectator x
    (X:=test y * X) (by rw [act_mul,test_self,hq,zero_mul,mul_zero,add_zero])
    (by rw [act_mul,minusP_test x y h,hp,zero_mul,mul_zero,add_zero]),mul_zero]

theorem defect_coord (x y : Cell n) (h : x ≠ y) (X : Repeat.End)
    (hx : Repeat.act (test x) X = 0) (hy : Repeat.act (test y) X = 0) :
    defect x y X = 0 := by
  have h' : Repeat.act (test y) (minusP x) = 0 := by
    rw [act_flip,minusP_test x y h,neg_zero]
  have r : Repeat.act (test y) (Repeat.act (minusP x) X) = 0 := by
    rw [act_swap h',hy,map_zero]
  have a : Repeat.act (test x) (test y * X) = 0 := by
    rw [act_mul,test_self,hx,zero_mul,mul_zero,add_zero]
  have eq := integrate_of_commute x a
  rw [act_mul,minusP_test x y h,zero_mul,zero_add] at eq
  rw [defect_zero,integrate_of_commute y r,eq]
  ring

theorem double_ward (f : R) (z : Raw n) (d : ℝ) (x y : Cell n) (h : x ≠ y) :
    let X := (grid n (normal f)).wick (Semi.displaced (Fock n) z d)
    vacuum (Repeat.act (minusP y) (Repeat.act (minusP x) X)) =
      4 * vacuum (test x * (test y * X)) := by
  exact (defect_zero x y _).mp (smeared_induction f z d x y h (defect x y)
    (defect_coord x y h) (defect_local x y h) (fun X hq hp =>
      (defect_swap x y X).trans (defect_local y x (Ne.symm h) X hq hp)))

#print axioms defect_zero
#print axioms defect_swap
#print axioms defect_local
#print axioms defect_coord
#print axioms double_ward

end ADM.Split.FlatPair
