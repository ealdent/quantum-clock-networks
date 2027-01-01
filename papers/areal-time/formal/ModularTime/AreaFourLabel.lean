import ModularTime.AreaRecords

/-! An experiment with two possible observations and two labels
inside each. Hiding the low frequencies still leaves a strict risk
penalty if the two observations are hard to distinguish. -/
noncomputable section
namespace ModularTime.Gowdy.Sharp
open Finset Real Meter Meter.Record
set_option maxHeartbeats 1100000

variable {I : Type*} [Fintype I] {ε t U : ℝ}

theorem projection (s : Finset I) (w d : I → ℝ)
    (hd : ∑ i, w i*d i^2 = 1) (hs : ∑ i ∈ s, w i*d i^2 = U) (hu : 4/5 ≤ U) :
    ∃ r : I → ℝ, (∀ i, r i = 0 ∨ (i ∈ s ∧ r i = d i/U)) ∧
      (∑ i, w i*(r i-d i)*d i = 0) ∧
      ∑ i, w i*(r i-d i)^2 ≤ 1/4 := by
  classical
  let r (i : I) := if i ∈ s then d i / U else 0
  have hU : 0 < U := by linarith
  have h1 : ∑ i, w i * r i * d i = 1 := by
    rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [r,hi])]
    have h (i : I) (hi : i ∈ s) : w i*r i*d i = w i*d i^2/U := by
      rw [show r i=d i/U from if_pos hi]
      ring
    rw [sum_congr rfl h,← sum_div,hs,div_self hU.ne']
  have h2 : ∑ i, w i * r i^2 = 1/U := by
    rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [r,hi])]
    have h (i : I) (hi : i ∈ s) : w i*r i^2 = w i*d i^2/U^2 := by
      rw [show r i=d i/U from if_pos hi]
      ring
    rw [sum_congr rfl h,← sum_div,hs]
    field_simp
  refine ⟨r,fun i => ?_,?_,?_⟩
  · by_cases hi : i ∈ s
    · exact Or.inr ⟨hi,if_pos hi⟩
    exact Or.inl (if_neg hi)
  · simp_rw [show ∀ i, w i*(r i-d i)*d i = w i*r i*d i-w i*d i^2 from fun i => by ring]
    rw [sum_sub_distrib,h1,hd,sub_self]
  · simp_rw [show ∀ i, w i*(r i-d i)^2 = w i*r i^2-2*(w i*r i*d i)+w i*d i^2
      from fun i => by ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h1,h2,hd]
    linarith only [(div_le_iff₀ hU).mpr (by linarith : 1 ≤ (5/4)*U)]

theorem preparation (w d r : I → ℝ)
    (hd : ∑ i, w i*d i^2 = 1) (ho : ∑ i, w i*(r i-d i)*d i = 0)
    (hr : ∑ i, w i*(r i-d i)^2 ≤ 1/4) (ht : t^2 = 1-ε^2/2)
    {a b : ℝ} (ha : a^2=1) (hb : b^2=1) :
    (∑ i, w i * (a*ε*r i - (a*ε+b*t)*d i)^2) ≤ 1 - ε^2/4 := by
  have h (i : I) : w i * (a*ε*r i - (a*ε+b*t)*d i)^2 =
      (a^2*ε^2)*(w i*(r i-d i)^2) + (b^2*t^2)*(w i*d i^2) -
      (2*a*b*t*ε)*(w i*(r i-d i)*d i) := by ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,ho,hd,ha,hb,ht]
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg ε)]

def mse (p g : I → ℝ) (v : ℝ) := ∑ i, p i*(g i-v)^2

theorem split_risk (p g : I → ℝ) (v t : ℝ) (hp : ∑ i, p i = 1) :
    (mse p g (v+t)+mse p g (v-t))/2 = mse p g v + t^2 := by
  have h (i : I) : p i*(g i-(v+t))^2+p i*(g i-(v-t))^2 =
      2*(p i*(g i-v)^2)+2*p i*t^2 := by ring
  unfold mse
  rw [← sum_add_distrib]
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,hp]
  ring

/-- The risk exceeds the normalized infinite-data value one by
a fixed amount. The two inner labels are exactly indistinguishable. -/
theorem four (f : I → Record) (g : I → ℝ) (hp : ∑ i, (f i).p = 1)
    (hq : ∑ i, (f i).q = 1) (h : 3/4 ≤ ∑ i, (f i).aff)
    (ht : t^2 = 1-ε^2/2) :
    let p := fun i => (f i).p
    let q := fun i => (f i).q
    1 + ε^2/4 ≤ max (max (mse p g (ε+t)) (mse p g (ε-t)))
      (max (mse q g (-ε+t)) (mse q g (-ε-t))) := by
  intro p q
  have hu : 3*ε^2/4 ≤ max (mse p g ε) (mse q g (-ε)) := by
    apply le_trans _ (risk f ε (-ε) g)
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ε)]
  have hv (a b : ℝ) : (a+b)/2 ≤ max a b := by linarith only [le_max_left a b,le_max_right a b]
  have hx := hv (mse p g (ε+t)) (mse p g (ε-t))
  have hy := hv (mse q g (-ε+t)) (mse q g (-ε-t))
  rw [split_risk p g ε t hp] at hx
  rw [split_risk q g (-ε) t hq] at hy
  refine le_trans ?_ (max_le_max hx hy)
  rw [max_add_add_right]
  linarith only [hu,ht]

end ModularTime.Gowdy.Sharp
