import GowdySpectrumNoise

/-!
# A finite set of charge sectors per harmonic

Measure the spectral edge for five pairs of harmonics chosen from
k,2k,3k,4k. For a forward interval the edge is the least joint
eigenvalue. For a backward interval take the greatest. The common
scalar part cancels from the five-term combination, even if unknown.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Charges
open Calibration

open Classical in
def endpoint (T : Observable) (S : Set ℝ) :=
  if BddBelow (levels T) then sInf S else sSup S

def observed (T : Observable) (i j : ℕ) := endpoint T (sector T i j)

def multiple (i p : ℕ) := (p+1)*i + p

theorem frequency_multiple (i p : ℕ) : freq (multiple i p) = (p+1:ℝ)*freq i := by
  unfold multiple freq
  push_cast
  ring

def five (g : ℕ → ℕ → ℝ) (i : ℕ) :=
  let j := multiple i 1
  let l := multiple i 2
  let m := multiple i 3
  (-9:ℝ)*g i j + 2*g i l + 6*g i m + 3*g j l - 2*g l m

def scan (g : ℕ → ℕ → ℝ) (i : ℕ) := (Back.period/24)*five g i/freq i

theorem centered_spacing (T : Observable) (i j : ℕ) :
    spacing T i j = Back.period/2 * (observed T i j - endpoint T (levels T)) := by
  unfold spacing observed endpoint
  split <;> rfl

theorem scalar_cancels (g : ℕ → ℕ → ℝ) (c : ℝ) (i : ℕ) :
    scan (fun p q => g p q + c) i = scan g i := by
  simp only [scan,five]
  ring

theorem five_spacing (T : Observable) (i : ℕ) :
    five (spacing T) i = Back.period/2 * five (observed T) i := by
  simp only [five,centered_spacing]
  ring

theorem five_combination (f : ℕ → ℝ) (i : ℕ) :
    five (combination f) i = 12*freq i*f i := by
  simp only [five,combination,frequency_multiple]
  norm_num
  ring

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem five_formula (i : ℕ) :
    five (spacing (accumulated hs ha ht).metricMean) i = 12*freq i*line hs ha ht i := by
  rw [←five_combination]
  unfold five
  dsimp only
  rw [joint_spacing hs ha ht i (multiple i 1) (by unfold multiple; omega),
    joint_spacing hs ha ht i (multiple i 2) (by unfold multiple; omega),
    joint_spacing hs ha ht i (multiple i 3) (by unfold multiple; omega),
    joint_spacing hs ha ht (multiple i 1) (multiple i 2) (by unfold multiple; omega),
    joint_spacing hs ha ht (multiple i 2) (multiple i 3) (by unfold multiple; omega)]

theorem scan_exact : scan (observed (accumulated hs ha ht).metricMean) = line hs ha ht := by
  funext i
  have hk := (freq_pos i).ne'
  have e := five_formula hs ha ht i
  rw [five_spacing] at e
  rw [scan,div_eq_iff hk]
  linear_combination e/12

/-- The first n windows of the estimator use only j<k<12n. -/
theorem finite_access (g h : ℕ → ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (he : ∀ j k, j < k → k < 12*n → g j k = h j k) :
    estimate (scan g) n = estimate (scan h) n := by
  apply finite_data _ _ _ hn
  intro i hi
  unfold scan five
  dsimp only
  rw [he i (multiple i 1) (by unfold multiple; omega) (by unfold multiple; omega),
    he i (multiple i 2) (by unfold multiple; omega) (by unfold multiple; omega),
    he i (multiple i 3) (by unfold multiple; omega) (by unfold multiple; omega),
    he (multiple i 1) (multiple i 2) (by unfold multiple; omega) (by unfold multiple; omega),
    he (multiple i 2) (multiple i 3) (by unfold multiple; omega) (by unfold multiple; omega)]

#print axioms scalar_cancels
#print axioms five_formula
#print axioms scan_exact
#print axioms finite_access
end Charges
end ADM.Gowdy.Operator.Spectrum
