import TorusSharpFiniteCompare

/-! # Two centered errors controlled by nested projection onto intervals -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set Polynomial
open scoped Topology InnerProductSpace
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}


private theorem nested {r s n m c t : ℝ} (hr : 0 < r) (hn : 0 ≤ n)
    (hm : n ≤ m) (hc : |c| ≤ r*n) (hs : s = r * max (-n) (min n t)) :
    |s-c| + |r * max (-m) (min m t) - s| = |r * max (-m) (min m t) - c| := by
  subst s
  rcases le_total n t with h|h
  · rw [min_eq_left h,max_eq_right (by linarith only [hn] : -n ≤ n)]
    have h₁ : c ≤ r*n := (abs_le.mp hc).2
    have h₂ : r*n ≤ r * max (-m) (min m t) :=
      mul_le_mul_of_nonneg_left (le_max_of_le_right (le_min hm h)) hr.le
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂),
      abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    ring
  rw [min_eq_right h,min_eq_right (h.trans hm)]
  rcases le_total t (-n) with h' | h'
  · rw [max_eq_left h']
    have h₁ : r*(-n) ≤ c := by rw [mul_neg]; exact (abs_le.mp hc).1
    have h₂ : r * max (-m) t ≤ r*(-n) :=
      mul_le_mul_of_nonneg_left (max_le (neg_le_neg hm) h') hr.le
    rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
    ring
  rw [max_eq_right h',max_eq_right ((neg_le_neg hm).trans h'),sub_self,abs_zero,add_zero]

/-- Exact spectral transfer with the scaling chosen by the physical meter. -/
private def calibrated (ha : 0 < a) (hk : 0 < k) (n : ℕ) : Polynomial ℝ :=
  C (k / 2) * polynomials ha hk n

private theorem calibrated_apply (ha : 0 < a) (hk : 0 < k) (n : ℕ) (A : Detector)
    (x : ↥neutral) : aeval A.act (calibrated ha hk n) x = sensor ha hk A n x := by
  rw [calibrated,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,← Complex.coe_smul]
  rfl

private theorem calibrated_error (ha : 0 < a) (hk : 0 < k) (n : ℕ) (t : ℝ) :
    |(calibrated ha hk n).eval (smear (meter a k) t) -
      k/2 * max (-(n:ℝ)) (min (n:ℝ) t)| ≤ k/2/((n:ℝ)+1) := by
  have hy : smear (meter a k) t ∈ Icc (-(a/2)) (a/2) :=
    Ioo_subset_Icc_self ((meter_range ha hk) ▸ mem_range_self _)
  rw [calibrated,eval_mul,eval_C,← decode_exact ha hk (Nat.cast_nonneg n),
    ← mul_sub,abs_mul,abs_of_pos (half_pos hk)]
  exact (mul_le_mul_of_nonneg_left (polynomials_error ha hk n hy).le
    (half_pos hk).le).trans_eq (by ring)

private theorem scalar_estimate (ha : 0 < a) (hk : 0 < k) {n m : ℕ} (hm : n ≤ m)
    {c : ℝ} (hc : |c| ≤ k/2*(n:ℝ)) (t : ℝ) :
    let u := (calibrated ha hk n).eval (smear (meter a k) t)
    let v := (calibrated ha hk m).eval (smear (meter a k) t)
    max |u-c| |u-v| ≤ |v-c| + (k/2/((n:ℝ)+1) + 2*(k/2/((m:ℝ)+1))) := by
  intro u v
  let r := k/2 * max (-(n:ℝ)) (min (n:ℝ) t)
  let s := k/2 * max (-(m:ℝ)) (min (m:ℝ) t)
  have hr : |u-r| ≤ k/2/((n:ℝ)+1) := calibrated_error ha hk n t
  have hs : |s-v| ≤ k/2/((m:ℝ)+1) := by rw [abs_sub_comm]; exact calibrated_error ha hk m t
  have hn : |r-c| + |s-r| = |s-c| :=
    nested (half_pos hk) (Nat.cast_nonneg n) (by exact_mod_cast hm) hc rfl
  have hv := abs_sub_le s v c
  apply max_le
  · linarith only [abs_sub_le u r c,hr,hs,hn,hv,abs_nonneg (s-r),abs_nonneg (s-v)]
  · have ht := abs_sub_le r s v
    rw [abs_sub_comm r s] at ht
    linarith only [abs_sub_le u r v,hr,hs,hn,hv,ht,abs_nonneg (r-c)]

variable {x y : ↥neutral}

theorem Reading.finite_compare (R : Reading ha k i A L b) (hk : 0 < k) {n m : ℕ}
    (hm : n ≤ m) {c : ℝ} (hc : |c| ≤ k/2*(n:ℝ)) (x : ↥neutral) :
    max ‖sensor ha hk A n x - (c:ℂ) • x‖ ‖sensor ha hk A n x - sensor ha hk A m x‖ ≤
      ‖sensor ha hk A m x - (c:ℂ) • x‖ +
        (k/2/((n:ℝ)+1) + 2*(k/2/((m:ℝ)+1))) * ‖x‖ := by
  have hδ : 0 ≤ k/2/((n:ℝ)+1) + 2*(k/2/((m:ℝ)+1)) := by positivity
  have hg (p : Polynomial ℝ) (hp : ∀ t, |p.eval (smear (meter a k) t)| ≤
      |(calibrated ha hk m).eval (smear (meter a k) t) - c| +
        (k/2/((n:ℝ)+1) + 2*(k/2/((m:ℝ)+1)))) :
      ‖aeval A.act p x‖ ≤ ‖sensor ha hk A m x - (c:ℂ) • x‖ +
        (k/2/((n:ℝ)+1) + 2*(k/2/((m:ℝ)+1))) * ‖x‖ := by
    have he := R.polynomial_compare (p:=p) (q:=calibrated ha hk m - C c) hδ
      (by simpa only [eval_sub,eval_C] using hp) x
    rw [map_sub,ContinuousLinearMap.sub_apply,calibrated_apply,aeval_C,
      Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,← Complex.coe_smul] at he
    exact he
  apply max_le
  · have he := hg (calibrated ha hk n - C c)
      (fun t => by rw [eval_sub,eval_C]; exact (max_le_iff.mp (scalar_estimate ha hk hm hc t)).1)
    rw [map_sub,ContinuousLinearMap.sub_apply,calibrated_apply,aeval_C,
      Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,← Complex.coe_smul] at he
    exact he
  · have he := hg (calibrated ha hk n - calibrated ha hk m)
      (fun t => by rw [eval_sub]; exact (max_le_iff.mp (scalar_estimate ha hk hm hc t)).2)
    rw [map_sub,ContinuousLinearMap.sub_apply,calibrated_apply,calibrated_apply] at he
    exact he

#print axioms Reading.finite_compare
end ADM.Quantum.Sharp.Free
