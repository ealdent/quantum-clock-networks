import ModularTime.Swap
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Amplitudes in the orthonormal basis x, Ax, Bx, BAx for anticommuting
signs on one half of an entangled pair. Each vector is indexed by the two
sign labels. The report basis is a phased Walsh transform. -/
namespace ModularTime.Swap
open Real Finset
open scoped ComplexConjugate
noncomputable section

def report (z : ℂ) (k l : Outcome) : ℂ :=
  (if l.1 then (bit k.1 : ℂ) * z else 1) *
  (if l.2 then (bit k.2 : ℂ) * conj z else 1) / 2

def branch (rev : Bool) (k l : Outcome) : ℂ :=
  (if l.1 then (bit k.1 : ℂ) else 1) *
  (if l.2 then (bit k.2 : ℂ) else 1) *
  (if rev && l.1 && l.2 then -1 else 1) / 4

def amp (z : ℂ) (rev : Bool) (k : Outcome) :=
  ∑ l, conj (report z k l) * branch rev k l

theorem report_inner {z : ℂ} (hz : ‖z‖ = 1) (j k : Outcome) :
    ∑ l, conj (report z j l) * report z k l = if j = k then 1 else 0 := by
  have u : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have v : conj z * z = 1 := by rw [mul_comm, u]
  have factor (j k : Bool) (w : ℂ) (hw : conj w * w = 1) :
      (∑ l : Bool, conj (if l then (bit j : ℂ) * w else 1) *
        (if l then (bit k : ℂ) * w else 1)) = if j = k then 2 else 0 := by
    rw [Fintype.sum_bool]
    cases j <;> cases k <;> norm_num [bit,hw]
  rw [Fintype.sum_prod_type]
  unfold report
  simp only [map_div₀, map_mul, map_ofNat]
  let x (l : Bool) := conj (if l then (bit j.1 : ℂ) * z else 1) * (if l then (bit k.1 : ℂ) * z else 1)
  let y (l : Bool) := conj (if l then (bit j.2 : ℂ) * conj z else 1) *
    (if l then (bit k.2 : ℂ) * conj z else 1)
  trans ((∑ i, x i) * (∑ i, y i)) / 4
  · simp_rw [sum_mul, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    unfold x y
    ring
  · unfold x y
    rw [factor _ _ _ v, factor _ _ _ (by simpa using u)]
    simp only [Prod.ext_iff]
    split_ifs <;> norm_num <;> tauto

theorem amplitude_formula {z : ℂ} (hz : ‖z‖ = 1) (rev : Bool) (k : Outcome) :
    amp z rev k = (↑(if rev then z.re / 4 else (1+z.re)/4) : ℂ) := by
  have u : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have v : conj z * z = 1 := by rw [mul_comm, u]
  have c := Complex.add_conj z
  push_cast at c
  obtain ⟨i,j⟩ := k
  cases rev <;> cases i <;> cases j <;>
    norm_num [amp,Fintype.sum_prod_type,Fintype.sum_bool,branch,report,bit,u,v,map_ofNat] <;>
    linear_combination c / 8

def probability (z : ℂ) (rev : Bool) := ∑ k, ‖amp z rev k‖ ^ 2

theorem boundary {s : ℝ} (lo : 1/4 ≤ s) (hi : s ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ probability z false = s ∧ probability z true = (√s-1/2)^2 := by
  let t := 2*√s-1
  have sqs := sq_sqrt (show 0 ≤ s by linarith)
  have u : 0 ≤ 1-t^2 := by unfold t; nlinarith [sqrt_nonneg s]
  let z : ℂ := ⟨t,√(1-t^2)⟩
  have hz : ‖z‖ = 1 := by
    have a : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change t*t+√(1-t^2)*√(1-t^2) = 1
      rw [mul_self_sqrt u]
      ring
    nlinarith [norm_nonneg z]
  refine ⟨z,hz,?_,?_⟩ <;>
    simp only [probability, amplitude_formula hz, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Outcome,
      Bool.false_eq_true, if_false, if_true] <;> norm_num [z,t] <;> linarith

end
end ModularTime.Swap
