import GowdySpectrumCharges

/-!
# The joint spectral edge of two fixed angular charges

For distinct sites i,j the smallest forward energy in this sector is
attained by j+1 quanta at i, i+1 quanta of opposite charge at j and
no quanta elsewhere. This is a statement about joint eigenvalues of the
original mean change and two fixed circle actions.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Charges
open Occupation

variable {i j : ℕ}

def basic (i j : ℕ) : Pattern :=
  Finsupp.single i (0,j+1) + Finsupp.single j (i+1,0)

theorem left (h : i ≠ j) : basic i j i = (0,j+1) := by
  simp [basic,h]

theorem right (h : i ≠ j) : basic i j j = (i+1,0) := by
  simp [basic,h.symm]

theorem support (h : i ≠ j) : (basic i j).support = {i,j} := by
  ext k
  rw [Finsupp.mem_support_iff,Finset.mem_insert,Finset.mem_singleton]
  by_cases hk : k = i
  · subst k
    rw [left h]
    simp
  by_cases hj : k = j
  · subst k
    rw [right h]
    simp
  simp [basic,hk,hj]

def extremal (h : i ≠ j) : Balanced :=
  ⟨basic i j,by
    rw [Occupation.momentum,support h,Finset.sum_insert (by simpa using h),Finset.sum_singleton,left h,right h]
    simp only [Circular.charge,freq,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring⟩

def combination (f : ℕ → ℝ) (i j : ℕ) := f i * freq j + f j * freq i

def lineValue (A : Prescription) (i j : ℕ) :=
  edge A + (2 * combination (fun k => frequency (A.F k)) i j)/Back.period

theorem extremal_value (h : i ≠ j) (A : Prescription) :
    eigenvalue A (extremal h) = lineValue A i j := by
  unfold eigenvalue excess extremal lineValue edge
  dsimp only
  rw [support h,Finset.sum_insert (by simpa using h),Finset.sum_singleton,left h,right h]
  simp only [Circular.count,combination,freq,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  ring

theorem count_bounds (z : ℕ × ℕ) :
    Circular.charge z ≤ (Circular.count z:ℝ) ∧
    -Circular.charge z ≤ (Circular.count z:ℝ) := by
  simp only [Circular.charge,Circular.count,Nat.cast_add]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1,Nat.cast_nonneg (α := ℝ) z.2]

theorem lower (h : i ≠ j) (A : Prescription) (w : Balanced)
    (hi : Circular.charge (w.val i) = freq j) (hj : Circular.charge (w.val j) = -freq i) :
    lineValue A i j ≤ eigenvalue A w := by
  have hmi : i ∈ w.val.support := by
    by_contra hn
    rw [Finsupp.notMem_support_iff.mp hn] at hi
    exact (freq_pos j).ne (by simpa [Circular.charge] using hi)
  have hmj : j ∈ w.val.support := by
    by_contra hn
    rw [Finsupp.notMem_support_iff.mp hn] at hj
    exact (freq_pos i).ne' (by simpa [Circular.charge] using hj)
  have hsub : ({i,j} : Finset ℕ) ⊆ w.val.support := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hmi
    · exact hmj
  rw [lineValue,eigenvalue,edge,←add_div]
  apply div_le_div_of_nonneg_right _ positive_period.le
  apply add_le_add_left
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => 2 * frequency (A.F k) * Circular.count (w.val k)) hsub
    (fun k _ _ => mul_nonneg (mul_nonneg (by norm_num) (frequency_nonneg _)) (by positivity))
  rw [Finset.sum_insert (by simpa using h),Finset.sum_singleton] at he
  refine le_trans ?_ he
  rw [combination,mul_add,←mul_assoc,←mul_assoc]
  have hci := (count_bounds (w.val i)).1
  have hcj := (count_bounds (w.val j)).2
  rw [hi] at hci
  rw [hj,neg_neg] at hcj
  exact add_le_add (mul_le_mul_of_nonneg_left hci (mul_nonneg (by norm_num) (frequency_nonneg _)))
    (mul_le_mul_of_nonneg_left hcj (mul_nonneg (by norm_num) (frequency_nonneg _)))

variable {A : Prescription} (h : Strict A)
include h

theorem minimum (hne : i ≠ j) : IsLeast (sector A.metricMean i j) (lineValue A i j) := by
  constructor
  · refine (sector_iff h _ _ _).mpr ⟨extremal hne,(extremal_value hne A).symm,?_,?_⟩
    · simp [extremal,left hne,Circular.charge,freq]
    · simp [extremal,right hne,Circular.charge,freq]
  · intro e he
    obtain ⟨w,rfl,hi,hj⟩ := (sector_iff h _ _ _).mp he
    exact lower hne _ _ hi hj

theorem ground_min : IsLeast (levels A.metricMean) (edge A) := by
  constructor
  · exact ⟨h.ground,norm_ne_zero_iff.mp (h.ground_unit.trans_ne one_ne_zero),h.ground_graph⟩
  · intro r hr
    obtain ⟨w,hw⟩ := (h.resolution.eigenvalue_iff r).mp hr
    rw [←Complex.ofReal_injective hw]
    by_cases he : w = empty
    · rw [he,empty_value]
    · exact (h.strict_ground he).le

#print axioms extremal_value
#print axioms minimum
#print axioms ground_min
end Charges
end ADM.Gowdy.Operator.Spectrum
