import ModularTime.Orbit

/-! From normalized phase blocks to physical density matrices, with
their exact trace and total success score. -/
namespace ModularTime
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
noncomputable section
variable {I : Type*} {n : ℕ}

def dress (a : Fin n → I → ℝ) (X : Block (Fin n) I) :=
  sandwich (fun u => ↑(a u.1 u.2)) X

theorem dress_apply (a : Fin n → I → ℝ) (X : Block (Fin n) I) (u v : Fin n × I) :
    dress a X u v = ↑(a u.1 u.2 * a v.1 v.2) * X u v := by
  simp [dress,sandwich]

variable [Fintype I] [DecidableEq I] {X : Block (Fin n) I} {z : Fin n → ℂ}

def Calibrated (a : Fin n → I → ℝ) (z : Fin n → ℂ) (R : Block (Fin n) I) : Prop :=
  R.PosSemidef ∧ ∑ t, (n:ℂ)⁻¹ • orbit z R t = dress a 1

theorem valid (f : Frame z) (a : Fin n → I → ℝ) (hx : Seed X) :
    Calibrated a z (dress a X) := by
  refine ⟨sandwich_pos _ hx.pos, ?_⟩
  rw [← covariant_sum f hx]
  ext u v
  simp only [dress_apply,covariant,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,entry,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem trace_weight (f : Frame z) (a : Fin n → I → ℝ) (hx : Seed X) (t : Fin n) :
    (orbit z (dress a X) t).trace = ↑(weight a) := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,entry,dress_apply,same (f.unit _),
    hx.diag,if_true,one_mul,mul_one,weight,mass,Complex.ofReal_sum,sq]
  exact sum_comm

def score (z : Fin n → ℂ) (R : Block (Fin n) I) (E : Fin n → Block (Fin n) I) :=
  ∑ t, ((orbit z R t * E t).trace).re

omit [DecidableEq I] in
theorem born (z : Fin n → ℂ) (a : Fin n → I → ℝ) (X : Block (Fin n) I)
    (E : Fin n → Block (Fin n) I) :
    score z (dress a X) E = gain a X (rewind z E) := by
  let C (u v : Fin n × I) :=
    a u.1 u.2 * a v.1 v.2 * (X u v * rewind z E v u).re
  have e : gain a X (rewind z E) = ∑ u, ∑ v, C u v := by
    simp only [gain,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e]
  simp only [score,Matrix.trace,diag_apply,Matrix.mul_apply,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [C,entry,dress_apply,rewind_apply,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end
end ModularTime
