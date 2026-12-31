import SliceSiteScanBase

/-! # Shrinking-cone bounds for observed matrix elements and compressions -/

noncomputable section
namespace ADM.Slice.SiteGrid
open Pair LocalAction.Torus
open scoped Real
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {M k d ε : ℝ}

/-- Apply the scan before taking the norm, both in the hypothesis and in the
    conclusion. The one unrestricted site replaces one copy of ε. -/
theorem scan_bound_sharp (D : Op F →L[ℝ] G) (A : X → Op F) (B : Op F) (y : X)
    (hD : ‖D‖ ≤ 1) (hA : ∀ x, ‖A x‖ ≤ M)
    (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ)))
    (hout : ∀ x, d < k * chord x y → ‖D (A x * B - B * A x)‖ ≤ ε) (z : X) :
    ‖D (average A n z * B - B * average A n z)‖ ≤ ε + (2*M*‖B‖-ε)/(n:ℝ)^3 := by
  obtain ⟨i,hi⟩ := exceptional y hk hn hd z
  rw [scan_average]
  simpa only [grid_card,Nat.cast_pow] using
    one_outlier i (fun p => D (A (z + grid n p) * B - B * A (z + grid n p)))
      (scan_cap D hD _ B (hA _)) (fun p hp => hout _ (hi p hp))

theorem scan_bound (D : Op F →L[ℝ] G) (A : X → Op F) (B : Op F) (y : X)
    (hD : ‖D‖ ≤ 1) (hA : ∀ x, ‖A x‖ ≤ M)
    (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ))) (hε : 0 ≤ ε)
    (hout : ∀ x, d < k * chord x y → ‖D (A x * B - B * A x)‖ ≤ ε) (z : X) :
    ‖D (average A n z * B - B * average A n z)‖ ≤ ε + 2*M*‖B‖/(n:ℝ)^3 := by
  exact (scan_bound_sharp D A B y hD hA hk hn hd hout z).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_self _ hε) (by positivity)))

/-- A single grid works independently of the translation, scan, and operators. -/
theorem scan_cubic (hk : 0 < k) (hd : 0 < d) (hs : d ≤ k/(4*π)) :
    ∃ n : ℕ, 0 < n ∧ ∀ (D : Op F →L[ℝ] G) (A : X → Op F) (B : Op F) (y : X) {M ε : ℝ},
      ‖D‖ ≤ 1 → (∀ x, ‖A x‖ ≤ M) → 0 ≤ ε →
      (∀ x, d < k * chord x y → ‖D (A x * B - B * A x)‖ ≤ ε) → ∀ z : X,
      ‖D (average A n z * B - B * average A n z)‖ ≤ ε + 2*M*‖B‖*(4*π*d/k)^3 := by
  obtain ⟨n,hn,ht,hr⟩ := choose_grid hk hd hs
  refine ⟨n,hn,?_⟩
  intro D A B y M ε hD hA hε hout z
  have hm := (norm_nonneg _).trans (hA y)
  refine (scan_bound D A B y hD hA hk hn ht hε hout z).trans (add_le_add le_rfl ?_)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

/-- Only an upper bound on a real matrix element is required off the cone.
    The level ε may have either sign. -/
theorem scan_upper_sharp (D : Op F →L[ℝ] ℝ) (A : X → Op F) (B : Op F) (y : X)
    (hD : ‖D‖ ≤ 1) (hA : ∀ x, ‖A x‖ ≤ M)
    (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ)))
    (hout : ∀ x, d < k * chord x y → D (A x * B - B * A x) ≤ ε) (z : X) :
    D (average A n z * B - B * average A n z) ≤ ε + (2*M*‖B‖-ε)/(n:ℝ)^3 := by
  obtain ⟨i,hi⟩ := exceptional y hk hn hd z
  have h := scan_cap D hD _ B (hA (z + grid n i))
  rw [Real.norm_eq_abs] at h
  rw [scan_average,smul_eq_mul]
  simpa only [grid_card,Nat.cast_pow] using
    one_outlier_real i (fun p => D (A (z + grid n p) * B - B * A (z + grid n p)))
      ((le_abs_self _).trans h) (fun p hp => hout _ (hi p hp))

theorem scan_upper (D : Op F →L[ℝ] ℝ) (A : X → Op F) (B : Op F) (y : X)
    (hD : ‖D‖ ≤ 1) (hA : ∀ x, ‖A x‖ ≤ M)
    (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ))) (hε : 0 ≤ ε)
    (hout : ∀ x, d < k * chord x y → D (A x * B - B * A x) ≤ ε) (z : X) :
    D (average A n z * B - B * average A n z) ≤ ε + 2*M*‖B‖/(n:ℝ)^3 := by
  exact (scan_upper_sharp D A B y hD hA hk hn hd hout z).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_self _ hε) (by positivity)))

theorem scan_upper_cubic (hk : 0 < k) (hd : 0 < d) (hs : d ≤ k/(4*π)) :
    ∃ n : ℕ, 0 < n ∧ ∀ (D : Op F →L[ℝ] ℝ) (A : X → Op F) (B : Op F) (y : X) {M ε : ℝ},
      ‖D‖ ≤ 1 → (∀ x, ‖A x‖ ≤ M) → 0 ≤ ε →
      (∀ x, d < k * chord x y → D (A x * B - B * A x) ≤ ε) → ∀ z : X,
      D (average A n z * B - B * average A n z) ≤ ε + 2*M*‖B‖*(4*π*d/k)^3 := by
  obtain ⟨n,hn,ht,hr⟩ := choose_grid hk hd hs
  refine ⟨n,hn,?_⟩
  intro D A B y M ε hD hA hε hout z
  have hm := (norm_nonneg _).trans (hA y)
  refine (scan_upper D A B y hD hA hk hn ht hε hout z).trans (add_le_add le_rfl ?_)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

#print axioms scan_bound_sharp
#print axioms scan_bound
#print axioms scan_cubic
#print axioms scan_upper_sharp
#print axioms scan_upper
#print axioms scan_upper_cubic
end ADM.Slice.SiteGrid
