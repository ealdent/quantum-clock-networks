import ModularTime.AreaOrbitPrior

/-! Matching simultaneous covariance draws. The analytic input is the
single-mode affinity bound after a small change of frame. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 920000
variable {ι : Type*} {s : Finset ι} {a d b : ι → ℝ} {E C c : ℝ}

theorem covariance_overlap (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i)
    (hs : s.Nonempty) (hE : 0 < E) (hp : ∀ i ∈ s, 0 ≤ b i) (hu : ∀ i ∈ s, b i ≤ 1)
    (h : ∀ i ∈ s, 1-b i ≤ C*(c/span s a d)^2 * (d i^2 / blur s E a d i)) :
    1-∏ i ∈ s, b i ≤ C*c^2/E := by
  obtain ⟨hx,_,_,he⟩ := attain_scale ha hd hs hE
  refine ((affinity_product hp hu).trans (sum_le_sum h)).trans_eq ?_
  rw [← mul_sum,he]
  field_simp

/-- If the clock pairing has retained mass h, the observation pairing
can lose b more of it. All discarded outcomes have nonnegative loss. -/
theorem mean_test {x y t u : ι → ℝ} {g h b : ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i)
    (hm : h-b ≤ ∑ i ∈ s, u i) (hg : ∀ i ∈ s, g^2 ≤ (x i - y i)^2) :
    (h-b)*g^2/4 ≤ ∑ i ∈ s, u i*((t i-x i)^2+(t i-y i)^2)/2 := by
  calc
    _ ≤ (∑ i ∈ s, u i)*g^2/4 := by gcongr
    _ = ∑ i ∈ s, u i*g^2/4 := by rw [sum_mul,sum_div]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have h' : g^2 ≤ 2*((t i-x i)^2+(t i-y i)^2) := by
        linarith only [hg i hi,sq_nonneg (2*t i-x i-y i)]
      linarith only [mul_le_mul_of_nonneg_left h' (hu i hi)]

end ModularTime.Gowdy.Typical
