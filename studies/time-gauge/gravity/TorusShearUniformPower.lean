import TorusShearUniformBernoulli
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Real.Sqrt

/-! # A finite-record power bound that allows outcomes of zero probability -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter
open Set Trials
variable {ι : Type} [Fintype ι] {P Q : ι → ℝ} {e : ℝ} {N : ℕ}

def affinity (P Q : ι → ℝ) := ∑ i, Real.sqrt (P i) * Real.sqrt (Q i)

private theorem affinity_product (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (N : ℕ) :
    affinity (Trials.weight P : Record ι N → ℝ) (Trials.weight Q) = affinity P Q ^ N := by
  unfold affinity
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (sq_eq_sq₀ (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)).mp ?_
  rw [mul_pow,Real.sq_sqrt (weight_nonneg hP r),Real.sq_sqrt (weight_nonneg hQ r),
    Trials.weight,Trials.weight,← Finset.prod_mul_distrib,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_pow,Real.sq_sqrt (hP _),Real.sq_sqrt (hQ _)]

private theorem tangent_bound {x y t z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    2*t*(Real.sqrt x*Real.sqrt y) ≤ x + t^2*y - (1-t^2)*(x*z-y*z) := by
  have h₁ : 2*t*(Real.sqrt x*Real.sqrt y) ≤ t^2*x+y := by
    have h := sq_nonneg (t*Real.sqrt x-Real.sqrt y)
    rw [sub_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at h
    linarith only [h]
  have h₂ : 2*t*(Real.sqrt x*Real.sqrt y) ≤ x+t^2*y := by
    have h := sq_nonneg (Real.sqrt x-t*Real.sqrt y)
    rw [sub_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left h₁ hz.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hz.2)]

private theorem affinity_test (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hp : ∑ i, P i = 1) (hq : ∑ i, Q i = 1) (he : 0 ≤ e) (hf : e < 1/2)
    (D : ι → ℝ) (hD : ∀ i, D i ∈ Icc (0:ℝ) 1)
    (h₁ : 1-e ≤ ∑ i, P i * D i) (h₂ : ∑ i, Q i * D i ≤ e) :
    affinity P Q ^ 2 ≤ 4*e*(1-e) := by
  have hu (t : ℝ) : 2*t*affinity P Q ≤
      1 + t^2 - (1-t^2)*((∑ i, P i*D i)-(∑ i, Q i*D i)) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      tangent_bound (t:=t) (hP i) (hQ i) (hD i)
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,Finset.sum_sub_distrib,hp,hq,mul_one] at h
    exact h
  have ha : affinity P Q ≤ 1 := by linarith only [hu 1]
  have hn : 0 ≤ affinity P Q := Finset.sum_nonneg fun i _ => by positivity
  have H (t : ℝ) : 0 ≤ (1-e)*(t*t) + (-affinity P Q)*t + e := by
    rcases le_total t 0 with ht|ht
    · exact add_nonneg (add_nonneg (mul_nonneg (by linarith only [hf]) (mul_self_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn) ht)) he
    rcases le_total t 1 with ht'|ht'
    · have hu' := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂)
        (sub_nonneg.mpr (pow_le_one₀ ht ht' (n:=2)))
      linarith only [hu',hu t]
    have h₃ := mul_nonneg (sub_nonneg.mpr ht')
      (show 0 ≤ (1-e)*t-e by nlinarith only [hf,ht'])
    linarith only [h₃,mul_le_mul_of_nonneg_right ha ht]
  have h := discrim_le_zero H
  rw [discrim,neg_sq] at h
  linarith only [h]

/-- Every randomized decoder on independent records. No support or minimum
cell probability assumption is needed. -/
theorem affinity_power (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hp : ∑ i, P i = 1) (hq : ∑ i, Q i = 1) (he : 0 ≤ e) (hf : e < 1/2)
    (D : Record ι N → ℝ) (hD : ∀ i, D i ∈ Icc (0:ℝ) 1)
    (h₁ : 1-e ≤ ∑ i, Trials.weight P i * D i) (h₂ : ∑ i, Trials.weight Q i * D i ≤ e) :
    (affinity P Q ^ N)^2 ≤ 4*e*(1-e) := by
  rw [← affinity_product hP hQ]
  exact affinity_test (weight_nonneg hP) (weight_nonneg hQ) (weight_sum hp N) (weight_sum hq N)
    he hf D hD h₁ h₂

#print axioms affinity_power
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter
