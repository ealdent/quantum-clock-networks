import ModularTime.AreaAmbiguity

/-! A quantile-clipped power need only give a feasible moment.  Its distance
from the true (unbounded) moment need not converge uniformly over preparations.
The inputs are a threshold tail bound, integrated CDF error and a localized
uncertainty estimate. They do not assume a fourth moment. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Finset
set_option maxHeartbeats 650000

/-- U is the positive observed power divided by its true gain.
M is the population clipped power and T the threshold in canonical units. -/
structure Clip (τ P Q U : ℝ) : Prop where
  hP : 0 ≤ P
  hQ : 0 ≤ Q
  witnesses : ∃ T M : ℝ, 0 ≤ T ∧ 0 ≤ M ∧
    τ*(1-τ)*T ≤ P ∧ M ≤ P ∧ (1-τ)^2 ≤ M*Q ∧ M ≤ U ∧ U ≤ M + τ^2*T

variable {τ P Q U r : ℝ}

theorem Clip.bounds (h : Clip τ P Q U) (hτ : 0 < τ) (ht : τ < 1) :
    0 < U ∧ (1-τ)^2 * U ≤ P ∧ (1-τ)^2 ≤ U*Q := by
  obtain ⟨T,M,hT,hM,hT',hm,hk,hmu,hu⟩ := h.witnesses
  have h0 : 0 < 1-τ := by linarith
  have hq := hk.trans (mul_le_mul_of_nonneg_right hmu h.hQ)
  have hp : 0 < U := by
    by_contra! hu'
    have him := mul_nonpos_of_nonpos_of_nonneg hu' h.hQ
    exact (not_lt_of_ge (hq.trans him)) (sq_pos_of_pos h0)
  have hw : (1-τ)*U ≤ P := by
    nlinarith only [mul_le_mul_of_nonneg_left hu h0.le,
      mul_le_mul_of_nonneg_left hm h0.le, mul_le_mul_of_nonneg_left hT' hτ.le]
  exact ⟨hp,by nlinarith only [hw,mul_nonneg hτ.le (mul_nonneg h0.le hp.le)],hq⟩

theorem Clip.bound (h : Clip τ P Q U) (hτ : 0 < τ) (ht : τ < 1) (hr : 0 < r) :
    0 < U ∧ (1-τ)^2 * (floorLoss r U + 2) ≤ r*P + Q/r := by
  obtain ⟨hu,hp,hq⟩ := h.bounds hτ ht
  refine ⟨hu,?_⟩
  unfold floorLoss
  rw [sub_add_cancel,mul_add,mul_left_comm _ r U]
  apply add_le_add (mul_le_mul_of_nonneg_left hp hr.le)
  field_simp
  exact hq

def inflate (τ E W : ℝ) := (E + 2*W)/(1-τ)^2 - 2*W

theorem clip_band {ι : Type*} [Fintype ι] {r G w U P Q : ι → ℝ} {E : ℝ}
    (hτ : 0 < τ) (ht : τ < 1) (hr : ∀ i, 0 < r i)
    (hg : ∀ i, 0 < G i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, Clip τ (P i) (Q i) (U i/G i))
    (hbudget : (∑ i, w i*(r i*P i + Q i/r i - 2)) ≤ E) :
    (∀ i, 0 < U i) ∧
    floors w (fun i => r i/G i) U ≤ inflate τ E (∑ i, w i) := by
  have aux (i : ι) := (hc i).bound hτ ht (hr i)
  constructor
  · intro i
    simpa only [div_mul_cancel₀ _ (hg i).ne'] using mul_pos (aux i).1 (hg i)
  have sum : (1-τ)^2*(floors w (fun i => r i/G i) U + 2*∑ i, w i) ≤
      (∑ i, w i*(r i*P i + Q i/r i - 2)) + 2*∑ i, w i := by
    unfold floors
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    have eq : floorLoss (r i/G i) (U i) = floorLoss (r i) (U i/G i) := by
      unfold floorLoss; rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (aux i).2 (hw i)]
  unfold inflate
  rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne')),mul_comm]
  exact sum.trans (add_le_add_right hbudget _)

end ModularTime.Gowdy.Cov
