import ModularTime.SlackPrice

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Extra

def label (o i : I) : ℕ := if i = o then 0 else (Fintype.equivFin I i).val+1
def band (o i : I) : ℝ := 2 * label o i
def stride (n : ℕ) : ℝ := ((n:ℝ)+1)*Real.pi
def gap (o : I) (n : ℕ) (i : Option I) : ℝ := i.elim 0 (energy (band o) (eps n))

variable (o : I) (n : ℕ)

theorem epspos : 0 < eps n := by unfold eps;positivity

theorem band0 : band o o = 0 := by simp [band,label]

theorem base (i) : 0 ≤ band o i := by unfold band;positivity

theorem different : Function.Injective (band o) := by
  intro i j e
  have h : label o i = label o j := by
    unfold band at e
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e
  unfold label at h
  split_ifs at h with u v
  · exact u.trans v.symm
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  exact Nat.succ.inj h

theorem contrast (i : I) : dephase (gap o n) (stride n) (some i) = -1 := by
  let k := label o i * (n+1)
  have e : gap o n (some i) * stride n = (2*(k:ℝ)+1)*Real.pi := by
    change (eps n+band o i)*stride n = _
    unfold eps band stride k
    push_cast
    field_simp
    ring
  have a := congrArg (fun x : ℝ => (x:ℂ)) e
  push_cast at a
  rw [dephase,mul_assoc,a,show -Complex.I * ((2*(k:ℂ)+1) * Real.pi) =
      -((k:ℂ)*(2*Real.pi*Complex.I)+ Real.pi*Complex.I) by ring,
    Complex.exp_neg,Complex.exp_add,Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I,Complex.exp_pi_mul_I]
  simp

theorem cancel {q : I → ℝ} (r : ∑ i, q i = 1) :
    visible (shares q) (dephase (onMore (band o) (eps n)) (stride n)) = 1 := by
  have h : onMore (band o) (eps n) = energy (gap o n) (eps n) := by
    funext i
    cases i <;> simp [onMore,gap,energy,add_assoc]
  rw [h,origin_shift]
  have v : amplitude (shares q) (dephase (gap o n) (stride n)) = 0 := by
    rw [amplitude,Fintype.sum_option]
    have k : dephase (gap o n) (stride n) none = 1 := by simp [dephase,gap]
    simp only [contrast,k,shares,Option.elim_none,Option.elim_some,mul_one,mul_neg_one,
      sum_neg_distrib,← Complex.ofReal_sum,div_eq_mul_inv,← sum_mul,r]
    norm_num
  simp [visible,v]

end Extra

end ModularTime.Krylov
end
