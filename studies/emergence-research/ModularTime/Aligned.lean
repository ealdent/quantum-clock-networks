import ModularTime.Visibility

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

def oddLine (o : I) (i : I) : ℝ :=
  if i = o then 0 else 2*((Fintype.equivFin I i).val:ℝ)+1

def prescribed (o : I) (m : ℝ) (i : I) : ℝ :=
  if i = o then m else (1-m)/((univ.erase o).card:ℝ)

variable (o : I) {m : ℝ}

theorem odd0 : oddLine o o = 0 := by simp [oddLine]
theorem oddpos (i : I) (h : i ≠ o) : 0 < oddLine o i := by
  simp only [oddLine,if_neg h]
  positivity

theorem odd_inj : Function.Injective (oddLine o) := by
  intro i j h
  by_cases u : i = o
  · rw [u,odd0] at h
    exact u.trans (by by_contra k;exact (oddpos o j (Ne.symm k)).ne h)
  by_cases v : j = o
  · rw [v,odd0] at h
    exact False.elim ((oddpos o i u).ne' h)
  simp only [oddLine,if_neg u,if_neg v,add_left_inj] at h
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)

theorem oddphase (i : I) (w : i ≠ o) : dephase (oddLine o) Real.pi i = -1 := by
  let n := (Fintype.equivFin I i).val
  have a : oddLine o i = 2*(n:ℝ)+1 := if_neg w
  rw [dephase,a]
  push_cast
  rw [show -Complex.I * (2*(n:ℂ)+1) * Real.pi =
      -((n:ℂ)*(2*Real.pi*Complex.I)+ Real.pi*Complex.I) by ring,
    Complex.exp_neg,Complex.exp_add,Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I,Complex.exp_pi_mul_I]
  simp

variable [Nontrivial I]

theorem distribution (a : 0 < m) (b : m < 1) :
    (∀ i, 0 < prescribed o m i) ∧ ∑ i, prescribed o m i = 1 := by
  have n := card_pos.mpr (rest o)
  have e : ((univ.erase o).card:ℝ) ≠ 0 := by positivity
  constructor
  · intro i
    unfold prescribed
    split
    · exact a
    exact div_pos (sub_pos.mpr b) (by positivity)
  rw [← add_sum_erase _ _ (mem_univ o)]
  have q : ∑ i ∈ univ.erase o, prescribed o m i =
      ∑ _i ∈ univ.erase o, (1-m)/((univ.erase o).card:ℝ) :=
    sum_congr rfl (fun i h => if_neg (mem_erase.mp h).1)
  rw [q,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ e]
  simp [prescribed]

omit [Nontrivial I] in
theorem aligned (q : I → ℝ) (n : ∑ i, q i = 1) :
    visible q (dephase (oddLine o) Real.pi) = 1-(2*q o-1)^2 := by
  have v : amplitude q (dephase (oddLine o) Real.pi) = ((2*q o-1:ℝ):ℂ) := by
    rw [amplitude,← add_sum_erase _ _ (mem_univ o)]
    have h : ∑ i ∈ univ.erase o, (q i:ℂ)*dephase (oddLine o) Real.pi i =
        -((∑ i ∈ univ.erase o, q i):ℝ) := by
      push_cast
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i k => by rw [oddphase o i (mem_erase.mp k).1,mul_neg_one]
    rw [h,dephase,odd0]
    rw [← add_sum_erase _ _ (mem_univ o)] at n
    rw [show (∑ i ∈ univ.erase o, q i) = 1-q o by linarith]
    push_cast
    simp
    ring
  rw [visible,v,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end ModularTime.Krylov
end
