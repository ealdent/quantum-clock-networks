import WhiteCubicCore
import HalfUnitaryControl

/-! # A lower bound on the Gaussian norm for a finite band of cubic data -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open HJ.Oscillation (weak_mode weak_square)

/-- Test the diagonal trilinear form with its own weight in the first slot.
This also detects a sign-changing weight. -/
def target (a : R) (k : ℕ) : ℝ := avg (a*a*(HJ.mode k * HJ.mode k))

def block (a : R) (K n : ℕ) : Space := ∑ i ∈ Finset.range n, probe a (K+i)
def mass (a : R) (K n : ℕ) : ℝ := ∑ i ∈ Finset.range n, target a (K+i)

theorem block_sq (a : R) (K n : ℕ) :
    ‖block a K n‖^2 = ∑ i ∈ Finset.range n, ‖probe a (K+i)‖^2 := by
  have e : ⟪block a K n,block a K n⟫_ℂ =
      ∑ i ∈ Finset.range n, ⟪probe a (K+i),probe a (K+i)⟫_ℂ := by
    rw [block,sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    intro j _ hji
    exact probe_orthogonal _ (by omega)
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),e,map_sum]

theorem block_inner (a : R) (K n : ℕ) (ψ : Space) :
    ⟪block a K n,ψ⟫_ℂ = ∑ i ∈ Finset.range n,
      coefficient ψ a (HJ.mode (K+i)) (HJ.mode (K+i)) := by
  rw [block,sum_inner]
  rfl

theorem blocks {a : R} (ha : a ≠ 0) :
    ∃ K : ℕ, ∀ n : ℕ, ‖block a K n‖^2 ≤ n * variance a ∧
      n * (variance a / 4) ≤ mass a K n := by
  have hv := variance_pos ha
  have h : Tendsto (fun k => variance a/2 + 2*avg (a*HJ.mode k)^2) atTop
      (𝓝 (variance a/2)) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      (((weak_mode a).pow 2).const_mul (2:ℝ)).const_add (variance a/2)
  have ht : Tendsto (target a) atTop (𝓝 ((1/2:ℝ)*variance a)) := weak_square (a*a)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    ((h.eventually (gt_mem_nhds (show variance a/2 < variance a by linarith))).and
      (ht.eventually (lt_mem_nhds (show variance a/4 < (1/2:ℝ)*variance a by linarith)))))
  refine ⟨K,fun n => ⟨?_,?_⟩⟩
  · rw [block_sq]
    calc
      _ ≤ ∑ _i ∈ Finset.range n, variance a := by
        apply Finset.sum_le_sum
        intro i _
        have hh := hK (K+i) (Nat.le_add_right _ _)
        rw [probe_norm a hh.1]
        exact hh.2.1.le
      _ = _ := by simp
  · calc
      _ = ∑ _i ∈ Finset.range n, variance a/4 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hK (K+i) (Nat.le_add_right _ _)).2.2.le

theorem mass_lower {a : R} (ha : a ≠ 0) {K n : ℕ}
    (hm : n * (variance a / 4) ≤ mass a K n) (c : ℂ) :
    (n * ‖c‖^2 * variance a / 16) * (n * variance a) ≤ ‖c * (mass a K n : ℂ)‖^2 := by
  have hv := variance_pos ha
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = ‖c‖^2 * ((n:ℝ)*(variance a/4))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by positivity)

theorem block_upper {a : R} {K n : ℕ} (hn : ‖block a K n‖^2 ≤ n * variance a)
    (ψ : Space) : ‖⟪block a K n,ψ⟫_ℂ‖^2 ≤ ‖ψ‖^2 * (n * variance a) := by
  calc
    _ ≤ (‖block a K n‖ * ‖ψ‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = ‖ψ‖^2 * ‖block a K n‖^2 := by rw [mul_pow,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- Matching just n high-mode coefficients forces the squared Gaussian norm
to grow at least linearly in n. The starting frequency depends only on a. -/
theorem cutoff_floor {a : R} (ha : a ≠ 0) :
    ∃ K : ℕ, ∀ (n : ℕ) (c : ℂ) (ψ : Space),
      (∀ i < n, coefficient ψ a (HJ.mode (K+i)) (HJ.mode (K+i)) =
        c * (target a (K+i) : ℂ)) →
      (n:ℝ)*‖c‖^2 * variance a / 16 ≤ ‖ψ‖^2 := by
  obtain ⟨K,hK⟩ := blocks ha
  refine ⟨K,fun n c ψ he => ?_⟩
  by_cases h : n = 0
  · simp [h]
  have hv := variance_pos ha
  have e : ⟪block a K n,ψ⟫_ℂ = c * (mass a K n : ℂ) := by
    rw [block_inner,mass,Complex.ofReal_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)*variance a by positivity)
  exact (mass_lower ha (hK n).2 c).trans (e ▸ block_upper (hK n).1 ψ)

#print axioms block_sq
#print axioms blocks
#print axioms cutoff_floor
end ADM.Quantum.HalfFock.WhiteCubic
