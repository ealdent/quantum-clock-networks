import ModularTime.AreaRecords

/-! Three possible charges for each frequency. The choice depends on
the two laws of actual requests, never on a postselected history. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real
set_option maxHeartbeats 850000
variable {I K : Type*} [Fintype I] [Fintype K]
variable {m T B R A : ℝ} {j a e r γ : I → ℝ}

/-- Per unit of the uniform local comparison constant. -/
def comparison (m B R j a e g x y r : ℝ) : Prop :=
  if min a (R*e/j) ≤ m*B/j then
    if a ≤ R*e/j then r ≤ x*g^2 else r ≤ R*y/j*g^2
  else r^2*j ≤ y*x*g^2

/-- All sectors, times and histories of a fixed frequency. Here x
and y are the expected visits and heating in one sector, respectively. -/
theorem collect {j g : ℝ} (hj : 0 < j) (x y f : K → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : ∀ k, comparison m B R j (∑ k, x k) (∑ k, y k) g (x k) (y k) (f k)) :
    comparison m B R j (∑ k, x k) (∑ k, y k) g (∑ k, x k) (∑ k, y k) (∑ k, f k) := by
  unfold comparison at *
  split_ifs at * with hh ha
  · simpa only [← sum_mul] using sum_le_sum (s:=univ) (fun k _ => h k)
  · simpa only [← sum_mul,← sum_div,← mul_sum] using sum_le_sum (s:=univ) (fun k _ => h k)
  · exact sectors hj hy hx h

theorem capped {j a e r g : ℝ} (hj : 0 < j) (ha : 0 ≤ a) (ham : a ≤ m)
    (hb : 0 < B) (he : 0 ≤ e) (hr : 0 ≤ R)
    (h : comparison m B R j a e g a e r) :
    let z := min (min a (R*e/j)) (m*B/j)
    r ≤ z*g^2 + √(e/B)*√(z*g^2) := by
  intro z
  have ht := truncate hj ha ham hb he hr
  have hz : 0 ≤ z := ht.1
  unfold comparison at h
  split_ifs at h with hm hn
  · have hh : z = a := (min_eq_left hm).trans (min_eq_left hn)
    exact h.trans (by rw [hh]; exact le_add_of_nonneg_right (by positivity))
  · have hh : z = R*e/j := (min_eq_left hm).trans (min_eq_right (le_of_not_ge hn))
    exact h.trans (by rw [hh]; exact le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ e/B),Real.sq_sqrt (by positivity : 0 ≤ z*g^2)]
    have hr' : B*a/j ≤ z := ht.2.2.2.2.resolve_left (fun heq =>
      hm (heq ▸ (min_le_right _ _)))
    calc
      r^2 ≤ e*a*g^2/j := (le_div_iff₀ hj).mpr h
      _ = e/B * (B*a/j*g^2) := by field_simp
      _ ≤ _ := by gcongr

theorem aggregate (hb : 0 < B) (hr : 0 ≤ R) (ht : R ≤ T) (hj : ∀ i, 0 < j i)
    (ha : a ∈ feasible m T) (he : ∀ i, 0 ≤ e i) (hc : ∑ i, e i ≤ B)
    (h : ∀ i, comparison m B R (j i) (a i) (e i) (γ i) (a i) (e i) (r i))
    (hmax : ∀ n ∈ allowed m T (R*B) (fee B j),
      ∑ i, n i*(γ i^2/overhead B j i) ≤ A) :
    ∑ i, r i ≤ 2*A + √(2*A) := by
  let z (i : I) := min (min (a i) (R*e i/j i)) (m*B/j i)
  have h' (i : I) := truncate (hj i) (ha.1.1 i) (ha.1.2 i) hb (he i) hr
  have hz : z ∈ feasible m T :=
    ⟨⟨fun i => (h' i).1,fun i => (h' i).2.1.trans (ha.1.2 i)⟩,
      (sum_le_sum (fun i _ => (h' i).2.1)).trans ha.2⟩
  have hf : ∑ i, j i*z i ≤ R*B := by
    apply le_trans (sum_le_sum (fun i _ => (h' i).2.2.1))
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hc hr
  have hu := effective hb hr ht hj hz (fun i => (h' i).2.2.2.1) hf hmax
  have he' (i : I) : 0 ≤ e i/B := div_nonneg (he i) hb.le
  have hz' (i : I) : 0 ≤ z i * γ i^2 := mul_nonneg (hz.1.1 i) (sq_nonneg _)
  have hl : ∑ i, e i/B ≤ 1 := by rw [← sum_div]; exact (div_le_one hb).mpr hc
  apply le_trans (sum_le_sum (fun i _ =>
    capped (hj i) (ha.1.1 i) (ha.1.2 i) hb (he i) hr (h i)))
  rw [sum_add_distrib]
  apply add_le_add hu
  apply Real.le_sqrt_of_sq_le
  apply le_trans (root_sum he' hz')
  exact (mul_le_of_le_one_left (sum_nonneg (fun i _ => hz' i)) hl).trans hu

end ModularTime.Gowdy.Design.Charge
