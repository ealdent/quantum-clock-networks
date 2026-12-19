import Formal.ClockPointerOperator

/-!
Check the full complex inner product. The
pointer basis change is a self-adjoint involution. The local
pinning operators are Hermitian on the full memory space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
open Readout
variable (w u v : Joint X)

def inner := ∑ i, ∑ j, dot (w i j) (u i j)
theorem inner_re : (inner w u).re = form w u := by
  simp only [inner,Complex.re_sum,form]

theorem turn_i : (inner w (Complex.I • u)).re = -(inner w u).im := by
  have d : inner w (Complex.I • u) = Complex.I * inner w u := by
    simp only [inner,dot,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => mul_left_comm ..
  rw [d,Complex.I_mul_re]

theorem inner_add : inner w (u+v) = inner w u + inner w v := by
  simp only [inner,dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem inner_conj : conj (inner u w) = inner w u := by
  simp only [inner,dot,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_comm ..

theorem inner_reflect : inner (reflect w) (reflect u) = inner w u := sum_comm

variable (M : Experiment X)

theorem dress_scalar (a : ℂ) : dress M (a • w) = a • dress M w := by
  simpa only [zero_smul,sub_zero,Pi.smul_def] using joint_linear w M w a 0

theorem inner_dress : inner (dress M w) (dress M u) = inner w u := by
  apply Complex.ext
  · rw [inner_re,inner_re,dressed]
  apply neg_injective
  rw [← turn_i,← turn_i,← dress_scalar,inner_re,inner_re,dressed]

theorem inner_pin (L : Ket Label) : inner w (pin u L) = inner (pin w L) u := by
  have t (p q : Joint X) : inner p (pin q L) =
      ∑ i, ∑ k, ∑ j, ∑ x, conj (p i j x) * (conj (L.amp k)*diff L q k i j x) := by
    simp only [inner,pin,dot,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have m (p q : Joint X) :=
    (show inner p (pin q L) =
      (∑ i, ∑ k, ∑ j, ∑ x, conj (p i j x) * (conj (L.amp k)*(L.amp k*q i j x))) -
      (∑ i, ∑ k, ∑ j, ∑ x, conj (p i j x) * (conj (L.amp k)*(L.amp i*q k j x))) by
      simp only [t,diff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib])
  rw [← inner_conj (pin w L) u,m,m]
  simp only [map_sub,map_sum,map_mul,starRingEnd_self_apply]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem inner_add_left : inner (w+u) v = inner w v + inner u v := by
  rw [← inner_conj _ v,inner_add,map_add,inner_conj,inner_conj]

theorem inner_scalar (a : ℂ) : inner w (a • u) = a * inner w u := by
  simp only [inner,dot,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm ..

theorem total_empty : total w = 0 ↔ w = 0 := by
  rw [total,sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => nonnegative _)]
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => nonnegative _),null_iff,
    mem_univ,forall_const]
  constructor
  · intro h; exact funext fun i => funext fun j => h i j
  rintro rfl _ _
  rfl

theorem dual (k : ∀ p, inner p w = inner p u) : w = u := by
  have h : inner (w-u) (w-u) = 0 := by
    rw [sub_eq_add_neg,inner_add,← neg_one_smul ℂ u,inner_scalar,k _]
    ring
  rw [← sub_eq_zero,← total_empty,← self,← inner_re,h,Complex.zero_re]

theorem linear_action (A : Joint X → Joint X) (k : ∀ p q, inner p (A q) = inner (A p) q)
    (a b : ℂ) : A (a • w + b • u) = a • A w + b • A u := by
  apply dual
  intro p
  rw [k,inner_add,inner_scalar,inner_scalar,← k,← k,inner_add,inner_scalar,inner_scalar]

end ClockNetwork.Notebook
