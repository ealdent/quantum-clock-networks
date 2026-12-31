import SliceFamilyRetime
import SliceFiberEinstein

/-! # Smooth time window and compact parameter for a translated metric family -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

variable {T r t : ℝ}

def cut (T r : ℝ) : ℝ :=
  r * Real.smoothTransition ((T^2-r^2)/(T^2-(T/2)^2))

theorem cut_smooth (_hT : 0 < T) : ContDiff ℝ ∞ (cut T) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

private theorem cut_pos (hT : 0 < T) : 0 < T^2-(T/2)^2 := by
  nlinarith [sq_pos_of_pos hT]

theorem cut_eq (hT : 0 < T) (hr : |r| ≤ T/2) : cut T r = r := by
  have h := pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sq_abs] at h
  rw [cut,Real.smoothTransition.one_of_one_le
    ((one_le_div (cut_pos hT)).mpr (sub_le_sub_left h _)),mul_one]

theorem cut_zero (hT : 0 < T) (hr : T ≤ |r|) : cut T r = 0 := by
  have h := pow_le_pow_left₀ hT.le hr 2
  rw [sq_abs] at h
  rw [cut, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (cut_pos hT).le),mul_zero]

theorem cut_bound (hT : 0 < T) (r : ℝ) : |cut T r| ≤ T := by
  by_cases hr : |r| ≤ T
  · rw [cut,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg r) (Real.smoothTransition.le_one _)).trans hr
  rw [cut_zero hT (le_of_not_ge hr), abs_zero]
  exact hT.le

def band (T : ℝ) : Set ℝ := Icc (-(2*T)) (2*T)

theorem band_compact (T : ℝ) : IsCompact (band T) := isCompact_Icc

def index (T η : ℝ) : ℝ := Fiber.clipped (2*T) η

theorem index_continuous (T : ℝ) : Continuous (index T) := Fiber.clipped_continuous _

theorem index_mem (hT : 0 < T) (η : ℝ) : index T η ∈ band T :=
  Fiber.clipped_mem (by positivity) η

def parameter (hT : 0 < T) (η : ℝ) : ↥(band T) := ⟨index T η, index_mem hT η⟩

theorem parameter_continuous (hT : 0 < T) : Continuous (parameter hT) :=
  (index_continuous T).subtype_mk (index_mem hT)

/-- The compact parameter gives the full translate, even on the tails of the real line. -/
theorem cut_index (hT : 0 < T) (ht : |t| ≤ T/2) (η : ℝ) :
    cut T (t+index T η) = cut T (t+η) := by
  by_cases h : |η| ≤ 2*T
  · rw [index,Fiber.clipped_eq h]
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  rcases lt_abs.mp (lt_of_not_ge h) with h|h
  · have he : index T η = 2*T := by
      rw [index,Fiber.clipped,min_eq_left h.le,max_eq_right (by linarith)]
    rw [he,cut_zero hT ((show T ≤ t+2*T by linarith).trans (le_abs_self _)),
      cut_zero hT ((show T ≤ t+η by linarith).trans (le_abs_self _))]
  · have he : index T η = -(2*T) := by
      rw [index,Fiber.clipped,min_eq_right (by linarith),max_eq_left (by linarith)]
    rw [he,cut_zero hT ((show T ≤ -(t+ -(2*T)) by linarith).trans (neg_le_abs _)),
      cut_zero hT ((show T ≤ -(t+η) by linarith).trans (neg_le_abs _))]

#print axioms cut_smooth
#print axioms cut_eq
#print axioms cut_bound
#print axioms cut_index

end ADM.Slice.Family
