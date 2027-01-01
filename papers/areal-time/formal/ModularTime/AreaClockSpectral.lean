import ModularTime.AreaClockGreen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Link prices for the spectral weight (1+k)^a. A first-moment
alternative suffices for a lower bound. A truncated first moment
suffices for an upper bound. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph
open Finset Real Set
set_option maxHeartbeats 1450000

variable {V H I : Type*} [Fintype V] [Fintype H] [Fintype I] (G : Network V H)
variable {a E δ S k d : ℝ}

def cost (r : V) (a E δ k : ℝ) := price G r (k/E) ((1+k)^a/δ^2)

theorem tilt (ha : a ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (hS : 0 < S) :
    min 1 (k/S)*(1+S)^a ≤ (1+k)^a := by
  rcases le_total k S with h|h
  · have ht : (1+k)/(1+S) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [min_eq_right ((div_le_one hS).mpr h),← le_div_iff₀ (by positivity : 0 < (1+S)^a),
      ← Real.div_rpow (by positivity) (by positivity)]
    have hu : k/S ≤ (1+k)/(1+S) := by
      rw [div_le_div_iff₀ hS (by positivity)]
      linarith
    apply hu.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ht ha.2
  · rw [min_eq_left ((one_le_div hS).mpr h),one_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ha.1

theorem bound (r : V) (ha : a ∈ Icc (0:ℝ) 1) (hE : 0 < E) (δ : ℝ)
    (hk : 0 ≤ k) (hS : 0 < S) :
    min 1 (k/S) * cost G r a E δ S ≤ cost G r a E δ k := by
  apply compare G r (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le).trans_eq (div_mul_cancel₀ k hS.ne'))
      hE.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tilt ha hk hS) (sq_nonneg _)

theorem clipping (r : V) (ha : a ∈ Icc (0:ℝ) 1) (hE : 0 < E) (δ : ℝ)
    (hS : 0 < S) (x k : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hk : ∀ i, 0 ≤ k i)
    (hm : ∑ i, x i*cost G r a E δ (k i) ≤ 2) :
    (∑ i, x i * min 1 (k i/S)) * cost G r a E δ S ≤ 2 := by
  rw [sum_mul]
  exact (sum_le_sum (s:=univ) (fun i _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound G r ha hE δ (hk i) hS) (hx i))).trans hm

theorem alternative (r : V) (ha : a ∈ Icc (0:ℝ) 1) (hE : 0 < E) (δ : ℝ)
    (x k : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hk : ∀ i, 0 ≤ k i) (hm : ∑ i, x i*k i ≤ S) :
    ∑ i, x i*cost G r a E δ (k i) ≤ cost G r a E δ S := by
  apply mean_price G r x (fun i => k i/E) (fun i => (1+k i)^a/δ^2) hx
  · simp only [← mul_div_assoc,← sum_div]
    exact div_le_div_of_nonneg_right hm hE.le
  simp only [← mul_div_assoc,← sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := (Real.concaveOn_rpow ha.1 ha.2).le_map_sum
    (t:=univ) (w:=x) (p:=fun i => 1+k i)
    (fun i _ => hx i) hs (fun i _ => show 0 ≤ 1+k i from add_nonneg zero_le_one (hk i))
  simp only [smul_eq_mul] at h
  apply h.trans
  apply Real.rpow_le_rpow _ _ ha.1
  · exact sum_nonneg (fun i _ => mul_nonneg (hx i) (add_nonneg zero_le_one (hk i)))
  · simp only [mul_add,mul_one,sum_add_distrib,hs]
    linarith only [hm]

theorem sharp_coeff (ha : a ∈ Icc (0:ℝ) 1) (hE : 0 < E) {k L ε : ℝ}
    (δ : ℝ) (hk : 0 ≤ k) (hS : 0 < S) (hL : S ≤ L) (he : 0 ≤ ε) :
    (min k L / E) * ((ε*S/L) * (E*(1+S)^a/(δ^2*S))) ≤ ε*((1+k)^a/δ^2) := by
  have hp : 0 < L := hS.trans_le hL
  have h0 : min k L / L = min 1 (k/L) := by
    rcases le_total k L with h|h
    · rw [min_eq_left h,min_eq_right ((div_le_one hp).mpr h)]
    · rw [min_eq_right h,min_eq_left ((one_le_div hp).mpr h),div_self hp.ne']
  rcases eq_or_ne δ 0 with rfl|hd
  · simp
  calc
    _ = ε*((min k L / L)*(1+S)^a/δ^2) := by field_simp
    _ ≤ _ := by
      rw [h0]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 1+S)
          (show 1+S ≤ 1+L by linarith) ha.1)
          (show 0 ≤ min 1 (k/L) by positivity)).trans (tilt ha hk hp)) (sq_nonneg _)) he

end ModularTime.Gowdy.ClockGraph
