import OscillatorADMCover

/-! # Smooth weighted means and a positive partition of unity -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


theorem mean_nonneg (f : R) (h : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_contra! hn
  have a := avg_pos (f - avg f • (1:R)) (fun x => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_pos.mpr (hn.trans_le (h x)))
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self] at a
  exact lt_irrefl _ a

namespace Cover
variable {s : Finset R} {δ : ℝ} (C : Cover s δ)

private def totalWeight := ∑ x ∈ C.centers, C.weight x

private theorem total_pos (y : Point) : 0 < eval y C.totalWeight := by
  rw [totalWeight,map_sum]
  exact C.total y

def partition (x : Point) :=
  C.weight x * reciprocal C.totalWeight (fun y => (C.total_pos y).ne')

theorem part_pos (x y : Point) : 0 ≤ eval y (C.partition x) := by
  rw [partition,map_mul,reciprocal_eval]
  exact mul_nonneg (C.nonneg _ _) (inv_nonneg.mpr (C.total_pos y).le)

theorem part_unit (y : Point) : ∑ x ∈ C.centers, eval y (C.partition x) = 1 := by
  simp only [partition,map_mul,reciprocal_eval,← Finset.sum_mul,← map_sum]
  exact mul_inv_cancel₀ (C.total_pos y).ne'

theorem part_loc (x y : Point) (h : eval y (C.partition x) ≠ 0)
    (f : R) (hf : f ∈ s) : |eval y f - eval x f| ≤ δ := by
  rw [partition,map_mul] at h
  exact C.loc _ _ (left_ne_zero_of_mul h) f hf

private theorem weight_pos (x : Point) : 0 < avg (C.weight x) :=
  avg_pos_of_point _ (C.nonneg x) x (C.positive x)

/-- Each integrated linear coefficient has unit mass on the torus. -/
def kernel (x : Point) := (avg (C.weight x))⁻¹ • C.weight x

theorem kernel_nonneg (x y : Point) : 0 ≤ eval y (C.kernel x) := by
  rw [kernel,map_smul,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (C.weight_pos x).le) (C.nonneg _ _)

theorem kernel_unit (x : Point) : avg (C.kernel x) = 1 := by
  rw [kernel,map_smul,smul_eq_mul,inv_mul_cancel₀ (C.weight_pos _).ne']

theorem integral_bounds (x : Point) (f : R) {a b : ℝ}
    (h : ∀ y, eval y (C.weight x) ≠ 0 → eval y f ∈ Icc a b) :
    avg (C.kernel x * f) ∈ Icc a b := by
  have lo (y : Point) : 0 ≤ eval y (C.kernel x * f - a • C.kernel x) := by
    rw [map_sub,map_mul,map_smul,smul_eq_mul]
    by_cases e : eval y (C.weight x) = 0
    · simp only [kernel,map_smul,e,smul_zero,zero_mul,mul_zero,sub_self,le_refl]
    rw [mul_comm a]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h y e).1 (C.kernel_nonneg x y))
  have hi (y : Point) : 0 ≤ eval y (b • C.kernel x - C.kernel x * f) := by
    rw [map_sub,map_mul,map_smul,smul_eq_mul]
    by_cases e : eval y (C.weight x) = 0
    · simp only [kernel,map_smul,e,smul_zero,zero_mul,mul_zero,sub_self,le_refl]
    rw [mul_comm b]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h y e).2 (C.kernel_nonneg x y))
  have u := mean_nonneg _ lo
  have v := mean_nonneg _ hi
  rw [map_sub,map_smul,kernel_unit,smul_eq_mul,mul_one] at u v
  exact ⟨sub_nonneg.mp u,sub_nonneg.mp v⟩

theorem integral_local (x : Point) (f : R) (hf : f ∈ s) :
    |avg (C.kernel x * f) - eval x f| ≤ δ := by
  have b := C.integral_bounds x f (a := eval x f - δ) (b := eval x f + δ)
    (fun y hy => by
      have e := abs_le.mp (C.loc x y hy f hf)
      exact ⟨by linarith,by linarith⟩)
  exact abs_le.mpr ⟨by linarith [b.1],by linarith [b.2]⟩

#print axioms part_unit
#print axioms integral_bounds
#print axioms integral_local
end Cover
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
