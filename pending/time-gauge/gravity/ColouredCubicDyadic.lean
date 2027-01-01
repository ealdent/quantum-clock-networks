import ColouredCubicCount

/-! # Exact shell criterion with an arbitrary nonnegative energy weight -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


theorem raw_lower {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) (p : Pair) :
    (r^3)^shell p ≤ raw r p := by
  obtain ⟨⟨i,j⟩,k⟩ := (shell_bounds p (shell p)).mp le_rfl
  have e : (r^3)^shell p = r^shell p * r^shell p * r^shell p := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]; ring
  rw [e,raw]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_of_le_one hr h i) (pow_le_pow_of_le_one hr h j)
      (by positivity) (by positivity))
    (pow_le_pow_of_le_one hr h k) (by positivity) (by positivity)

theorem patch_lower {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (n : ℕ) : (64*r^3)^n * w n ≤ ∑ p ∈ patch n, raw r p * w (shell p) := by
  calc
    _ = ∑ _p ∈ patch n, (r^3)^n * w n := by
      rw [Finset.sum_const,patch_card,nsmul_eq_mul,mul_pow]
      push_cast
      ring
    _ ≤ _ := Finset.sum_le_sum fun p hp => by
      rw [←shell_patch hp]
      exact mul_le_mul_of_nonneg_right (raw_lower hr h p) (hw _)

theorem necessary {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun p => raw r p * w (shell p))) :
    Summable (fun n : ℕ => (64*r^3)^n * w n) := by
  refine summable_of_sum_le (c:=∑' p, raw r p * w (shell p))
    (fun n => mul_nonneg (by positivity) (hw n)) fun s => ?_
  have hd : (↑s : Set ℕ).PairwiseDisjoint patch := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hi hj => hij ((shell_patch hi).symm.trans (shell_patch hj))
  calc
    _ ≤ ∑ n ∈ s, ∑ p ∈ patch n, raw r p * w (shell p) :=
      Finset.sum_le_sum fun n _ => patch_lower hr h hw n
    _ ≤ _ := by
      rw [←Finset.sum_biUnion hd]
      exact hs.sum_le_tsum _ fun p _ => mul_nonneg (raw_nonneg hr p) (hw _)

theorem shell_estimate {r : ℝ} (hr : 1 < 8*r) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (S : Finset Pair) (n : ℕ) :
    ∑ p ∈ S with shell p = n, raw r p * w (shell p) ≤
      (3 * (constant r)^2) * ((64*r^3)^n * w n) := by
  calc
    _ = ∑ p ∈ S with shell p = n, raw r p * w n := Finset.sum_congr rfl fun _ hp => by
      rw [(Finset.mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [←Finset.sum_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (shell_upper hr _ (fun _ hp => (Finset.mem_filter.mp hp).2)) (hw n)

theorem sufficient {r : ℝ} (hr : 1 < 8*r) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (64*r^3)^n * w n)) :
    Summable (fun p => raw r p * w (shell p)) := by
  have hr' : 0 < r := by linarith
  have t := hs.mul_left (3 * (constant r)^2)
  refine summable_of_sum_le (c:=∑' n : ℕ, 3*(constant r)^2*((64*r^3)^n * w n))
    (fun p => mul_nonneg (raw_nonneg hr'.le p) (hw _)) fun s => ?_
  have hm : ∀ p ∈ s, shell p ∈ s.image shell := fun p hp => Finset.mem_image_of_mem _ hp
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  exact (Finset.sum_le_sum (fun n _ => shell_estimate hr hw s n)).trans
    (t.sum_le_tsum _ fun n _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hw n)))

theorem dyadic_iff {r : ℝ} (hr : 1 < 8*r) (h : r ≤ 1) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    Summable (fun p => raw r p * w (shell p)) ↔
      Summable (fun n : ℕ => (64*r^3)^n * w n) :=
  ⟨necessary (by linarith) h hw,sufficient hr hw⟩

#print axioms patch_lower
#print axioms shell_estimate
#print axioms dyadic_iff
end ADM.Quantum.HalfFock.ColouredCubic
