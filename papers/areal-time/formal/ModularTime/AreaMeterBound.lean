import ModularTime.AreaHeatPair

/-! Bounds on the squared distance of purified outputs. The hypotheses
are the local overlap inequalities for the two choices of discarded-field
unitary in the text. Counts and charges can be expectations. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] {m T B A : ℝ} {j γ x y r e : ι → ℝ}

theorem fresh (hx : x ∈ allowed m T B j) (hy : y ∈ allowed m T B j)
    (ht : ∀ z ∈ allowed m T B j, ∑ i, z i * (γ i ^ 2 / 1) ≤ A)
    (hr : ∀ i, r i ≤ (x i + y i)*γ i^2) :
    ∑ i, r i ≤ 2*A := by
  apply le_trans (sum_le_sum (fun i _ => hr i))
  simp_rw [add_mul,sum_add_distrib]
  have h₁ := ht x hx
  have h₂ := ht y hy
  simp only [div_one] at h₁ h₂
  linarith only [h₁,h₂]

theorem root_sum (h : ∀ i, 0 ≤ x i) (k : ∀ i, 0 ≤ y i) :
    (∑ i, √(x i) * √(y i))^2 ≤ (∑ i, x i) * ∑ i, y i := by
  have b := sum_mul_sq_le_sq_mul_sq univ (fun i => √(x i)) (fun i => √(y i))
  simpa only [Real.sq_sqrt (h _),Real.sq_sqrt (k _)] using b

theorem overlap {j γ x y r e : ℝ} (hj : 0 < j) (hb : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e)
    (h₁ : j ≤ B → r ≤ (x+y)*γ^2)
    (h₂ : B < j → r^2*j ≤ e*y*γ^2) :
    let p := γ^2/(1+j/B)
    r ≤ 2*(x*p+y*p) + √(2*e/B)*√(y*p) := by
  dsimp only
  have hh : 0 < 1+j/B := by positivity
  rcases le_or_gt j B with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have ht : 1+j/B ≤ 2 := by linarith only [(div_le_one hb).mpr h]
    rw [← add_mul,← mul_div_assoc,← mul_div_assoc]
    apply le_trans (h₁ h)
    rw [le_div_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (x+y)*γ^2 by positivity)]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have id : 2*e/B*(y*(γ^2/(1+j/B))) = 2*(e*y*γ^2)/(B+j) := by
      field_simp
    rw [id,le_div_iff₀ (by positivity)]
    linarith only [h₂ h,mul_le_mul_of_nonneg_left h.le (sq_nonneg r)]

theorem coherent (hj : ∀ i, 0 < j i) (hb : 0 < B)
    (hx : x ∈ feasible m T) (hy : y ∈ feasible m T)
    (he : ∀ i, 0 ≤ e i) (hcost : ∑ i, e i ≤ B)
    (ht : ∀ z ∈ feasible m T, ∑ i, z i * (γ i^2 / (1+j i/B)) ≤ A)
    (h₁ : ∀ i, j i ≤ B → r i ≤ (x i+y i)*γ i^2)
    (h₂ : ∀ i, B < j i → r i^2*j i ≤ e i*y i*γ i^2) :
    ∑ i, r i ≤ 4*A + √(2*A) := by
  let p (i : ι) := γ i^2 / (1+j i/B)
  have hp (i : ι) : 0 ≤ y i*p i :=
    mul_nonneg (hy.1.1 i) (by have := hj i; unfold p; positivity)
  have he' (i : ι) : 0 ≤ 2*e i/B := by have := he i; positivity
  have hc : ∑ i, 2*e i/B ≤ 2 := by
    rw [← sum_div,← mul_sum,div_le_iff₀ hb]
    linarith only [hcost]
  refine le_trans (sum_le_sum (fun i _ =>
    overlap (hj i) hb (hx.1.1 i) (hy.1.1 i) (he i) (h₁ i) (h₂ i))) ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  apply add_le_add
  · linarith only [ht x hx,ht y hy]
  · apply Real.le_sqrt_of_sq_le
    exact (root_sum he' hp).trans (mul_le_mul hc (ht y hy)
      (sum_nonneg (fun i _ => hp i)) (by norm_num))

/-- Combine the high-mode sector bounds before the allocation bound.
Each sector can be a distinct adaptive history or a distinct time step. -/
theorem sectors {j g : ℝ} (hj : 0 < j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : ∀ i, r i ^ 2 * j ≤ x i * y i * g^2) :
    (∑ i, r i)^2 * j ≤ (∑ i, x i) * (∑ i, y i) * g^2 := by
  have hl (i : ι) : |r i| * √j ≤ √(x i) * √(y i) * |g| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,Real.sq_sqrt hj.le,
      Real.sq_sqrt (hx i),Real.sq_sqrt (hy i)]
    exact hu i
  have hh := sum_le_sum (s:=univ) (fun i _ => hl i)
  rw [← sum_mul,← sum_mul] at hh
  have hq := (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs r univ)
    (Real.sqrt_nonneg j)).trans hh
  have hm := pow_le_pow_left₀ (by positivity) hq 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs,Real.sq_sqrt hj.le] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (root_sum hx hy) (sq_nonneg _))

end ModularTime.Gowdy.Design.Charge
