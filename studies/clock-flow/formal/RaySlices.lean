import ClockFlow.RayPurity

/-! Two slices through a completely arbitrary factor projection. -/
noncomputable section
namespace ClockFlow.PhaseOrbit.Basis
open scoped ComplexConjugate
open Finset
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (T : Basis I A B)

theorem parallel_form (i j l : I) :
    T.panel (i,j) (i,l) =
    form T.U (fun x k => conj (T.U x k)) (T.parallel i) j l / Fintype.card I := by
  unfold panel
  congr 1
  simp only [v,form,parallel,U,Fintype.sum_prod_type,ite_mul,zero_mul,sum_ite_irrel,
    sum_const_zero,sum_ite_eq,mem_univ,if_true,bath,map_sum,map_mul,starRingEnd_self_apply,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_lhs =>
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun a _ => by ring

theorem crossed_form (i j k : I) :
    T.panel (i,j) (k,i) =
    form T.U T.U (T.crossed i) j k / Fintype.card I := by
  unfold panel
  congr 1
  simp only [v,form,crossed,U,Fintype.sum_prod_type,map_sum,map_mul,
    starRingEnd_self_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_lhs =>
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun s _ => by ring

theorem parallel_weight (i : I) :
    ∑ j, ∑ l, ‖T.panel (i,j) (i,l)‖^2 =
    Fintype.card A * T.part (i,i) / (Fintype.card I:ℝ)^2 := by
  simp only [T.parallel_form,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [form_sq T.ortho T.conjugate,T.parallel_sq]

theorem crossed_weight (i : I) :
    ∑ j, ∑ k, ‖T.panel (i,j) (k,i)‖^2 = 1 / (Fintype.card I:ℝ)^2 := by
  simp only [T.crossed_form,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [form_sq T.ortho T.ortho,T.crossed_sq]

end ClockFlow.PhaseOrbit.Basis
