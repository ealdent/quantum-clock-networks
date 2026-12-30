import ModularTime.Tint

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

open Extra

def mean (x q : I → ℝ) := ∑ i, q i * x i

def variance (x q : I → ℝ) := (∑ i, q i * x i ^ 2) - mean x q ^ 2

def tilt (M r : ℝ) (x : ℝ) := 1-r*(x-M)

variable {x q : I → ℝ} {V M b : ℝ}

theorem offset (v : 0 < V) (l : 0 ≤ M) (h : 0 < b) (k : b^2 * (V+M^2) < V) :
    ∃ s r : ℝ, 0 < s ∧ r * V = M+s ∧ b^2 * (1+r*(M+s)) = 1 := by
  let a := V/b^2 - V
  have u : M^2 < a := by
    rw [show a = V/b^2 - V from rfl,lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
    linarith
  have e := Real.sq_sqrt ((sq_nonneg M).trans u.le)
  have g : M < √a := by nlinarith [sqrt_nonneg a]
  refine ⟨√a-M,√a/V,by linarith,by rw [div_mul_cancel₀ _ v.ne'];ring,?_⟩
  rw [show M+(√a-M) = √a by ring,div_mul_eq_mul_div,← sq,e]
  unfold a
  field_simp
  ring

omit [DecidableEq I] in
theorem tilt_form (n : ∑ i, q i = 1) (h : mean x q = M) (r : ℝ) :
    ∑ i, q i * tilt M r (x i) = 1 := by
  have t (i : I) : q i * tilt M r (x i) = q i - r*(q i*x i) + r*M*q i :=
    by unfold tilt;ring
  unfold mean at h
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum,n,h]
  ring

omit [DecidableEq I] in
theorem tilt_first (n : ∑ i, q i = 1) (h : mean x q = M) (s r : ℝ)
    (l : r*variance x q = M+s) :
    ∑ i, q i * tilt M r (x i) * energy x s i = 0 := by
  have t (i : I) : q i * tilt M r (x i) * energy x s i =
      s * (q i * tilt M r (x i)) + (1+r*M)*(q i*x i) - r*(q i*x i^2) := by
    unfold tilt energy
    ring
  rw [variance,h] at l
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum,tilt_form n h]
  unfold mean at h
  rw [h]
  linarith

omit [DecidableEq I] in
theorem tilt_norm (n : ∑ i, q i = 1) (h : mean x q = M) (s r : ℝ)
    (l : r*variance x q = M+s) :
    ∑ i, q i * tilt M r (x i)^2 = 1+r*(M+s) := by
  have t (i : I) : q i * tilt M r (x i)^2 =
      (1+r*(M+s)) * (q i * tilt M r (x i)) - r*(q i * tilt M r (x i) * energy x s i) := by
    unfold tilt energy
    ring
  simp only [t,sum_sub_distrib,← mul_sum,tilt_form n h,tilt_first n h s r l,mul_one,mul_zero,sub_zero]

end Bandwidth

end ModularTime.Krylov
end
