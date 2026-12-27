import Frontiers.programmable_measurements.extensions.Branches

/-! The exact uniform distance in total variation. No restriction on
the input density matrix. The detector is restricted to mixtures of
sharp measurements, including stochastic processing of their labels. -/
namespace ProgMenu.Trine
open Matrix ProgMeas Finset
open scoped ComplexOrder
noncomputable section

theorem prob {ρ : Op} (s : IsState ρ) (i : Fin 3) :
    0 ≤ (proj i * ρ).trace.re ∧ (proj i * ρ).trace.re ≤ 1 := by
  have a (X : Op) (u : Xᴴ = X) (w : X * X = X) : 0 ≤ (X * ρ).trace.re := by
    have h := (s.1.mul_mul_conjTranspose_same X).trace_nonneg
    rw [u,trace_mul_cycle,w,Complex.nonneg_iff] at h
    exact h.1
  refine ⟨a _ (adj i) (idem i),?_⟩
  have z := a (1 - proj i) (compl i).isHermitian.eq (by
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,idem,
      sub_self,sub_zero])
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,s.2,Complex.sub_re,Complex.one_re] at z
  linarith

theorem two_sided {ρ : Op} (s : IsState ρ) (i : Fin 3) :
    |(best i * ρ).trace.re - (target i * ρ).trace.re| ≤ (2-r)/6 := by
  obtain ⟨a,b⟩ := prob s i
  simp only [best,target,Matrix.smul_mul,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,
    trace_add,trace_smul,trace_sub,s.2,Complex.add_re,Complex.sub_re,Complex.smul_re,
    Complex.one_re,smul_eq_mul]
  rw [abs_le]
  constructor
  · nlinarith [r_lt]
  · nlinarith [r_lt]

theorem three {x y z δ : ℝ} (a : |x| ≤ δ) (b : |y| ≤ δ) (c : |z| ≤ δ)
    (e : x+y+z = 0) : (1/2:ℝ) * (|x| + (|y| + |z|)) ≤ δ := by
  rw [abs_le] at a b c
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem attain : Near best ((2-r)/6) := by
  intro ρ s
  let x := fun i => (best i * ρ).trace.re - (target i * ρ).trace.re
  have total : ∑ i, x i = 0 := by
    simp only [x,sum_sub_distrib, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul,
      (physical best_mem).2,legitimate.2,sub_self]
  rw [tvDist,Fin.sum_univ_succ,Fin.sum_univ_two]
  apply three (two_sided s 0) (two_sided s 1) (two_sided s 2)
  rw [Fin.sum_univ_succ,Fin.sum_univ_two] at total
  rw [add_assoc]
  exact total

theorem closest {δ : ℝ} :
    (∃ P ∈ simulable 2 3, Near P δ) ↔ (2 - Real.sqrt 3)/6 ≤ δ := by
  constructor
  · rintro ⟨P,p,h⟩
    exact need p h
  · intro h
    exact ⟨best,best_mem,fun ρ s => (attain ρ s).trans h⟩

end
end ProgMenu.Trine
