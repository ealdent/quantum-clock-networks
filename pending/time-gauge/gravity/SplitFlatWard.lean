import SplitFlatLocal
import SplitFlatGram

/-! # Vacuum integration by parts for a metric polarization -/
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

open scoped ComplexConjugate

private theorem phi_symm (a : Addr n Slot) (v w : Repeat.State) :
    Grid.gram ((Fock n).φ a v) w = Grid.gram v ((Fock n).φ a w) := by
  rw [←Family.W_one]
  exact Wave.Frame.wick_symmetric _ _ _ _

theorem gram_minusP (x : Cell n) (v w : Repeat.State) :
    Grid.gram (minusP x v) w = Grid.gram v (minusP x w) := by
  rw [minusP,LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_add_neg,sub_eq_add_neg,
    ←neg_one_smul ℂ ((Fock n).φ (x,(1,1),true) v),
    ←neg_one_smul ℂ ((Fock n).φ (x,(1,1),true) w),
    Grid.gram_add_left,Grid.gram_add_right,Grid.gram_smul_left,Grid.gram_smul_right,
    map_neg,map_one,phi_symm,phi_symm]

theorem P_on_vac (x : Cell n) (a : Slot) :
    (Fock n).φ (x,a,true) 1 = Complex.I • (Fock n).φ (x,a,false) 1 := by
  simp only [Fock,W.system,Wave.Frame.family,Wave.Frame.lift,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_comm Complex.I]
  simp only [Grid.field_apply,MvPolynomial.pderiv_one,smul_zero,zero_add,
    Grid.raiseCoeff,Grid.mode,Bool.false_eq_true,ite_false,ite_true,mul_smul]

theorem minusP_on_vac (x : Cell n) : minusP x 1 = (-Complex.I) • (test x 1) := by
  rw [minusP,test,LinearMap.sub_apply,LinearMap.sub_apply,P_on_vac,P_on_vac,
    ←smul_sub,neg_smul,←smul_neg,neg_sub]

theorem integrate (x : Cell n) (X : Repeat.End) :
    vacuum (Repeat.act (minusP x) X) = vacuum (test x * X) + vacuum (X * test x) := by
  rw [act_def,map_smul,map_sub,smul_eq_mul]
  simp only [vact,Module.End.mul_apply,←gram_minusP,minusP_on_vac,map_smul,
    Grid.gram_smul_left,Grid.gram_smul_right,←gram_test,map_neg,Complex.conj_I,neg_neg]
  linear_combination
    (-Grid.gram (test x 1) (X 1) - Grid.gram 1 (X (test x 1))) * Complex.I_sq

theorem swap_of_zero {X Y : Repeat.End} (h : Repeat.act X Y = 0) : Y * X = X * Y := by
  rw [act_def,smul_eq_zero] at h
  exact (sub_eq_zero.mp (h.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))).symm

theorem integrate_of_commute (x : Cell n) {X : Repeat.End} (h : Repeat.act (test x) X = 0) :
    vacuum (Repeat.act (minusP x) X) = 2 * vacuum (test x * X) := by
  rw [integrate,swap_of_zero h,two_mul]

theorem spectator (x : Cell n) {X : Repeat.End} (h : Repeat.act (test x) X = 0)
    (g : Repeat.act (minusP x) X = 0) : vacuum (test x * X) = 0 := by
  have r := integrate_of_commute x h
  rw [g,map_zero,eq_comm,mul_eq_zero] at r
  exact r.resolve_left (by norm_num)

#print axioms gram_minusP
#print axioms P_on_vac
#print axioms minusP_on_vac
#print axioms integrate
#print axioms swap_of_zero
#print axioms integrate_of_commute
#print axioms spectator

end ADM.Split.FlatPair
