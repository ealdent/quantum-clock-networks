import GowdySpectrumJoint

/-!
# Identifying both positive endpoints from joint spectra

The observable is queried only through scalar spectral extrema and the
fixed rotations. Three charge sectors for each triple of sites recover
the signed single-site line. No occupation labels are supplied.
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

def extract (g : ℕ → ℕ → ℝ) (i : ℕ) :=
  let j := i+1
  let k := i+2
  (freq k * g i j + freq j * g i k - freq i * g j k) / (2*freq j*freq k)

def clock (T : Observable) := extract (spacing T)

theorem invert (f : ℕ → ℝ) (i : ℕ) : extract (combination f) i = f i := by
  unfold extract combination
  dsimp only
  have hj := (freq_pos (i+1)).ne'
  have hk := (freq_pos (i+2)).ne'
  field_simp
  ring

variable {s a t r b u : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem extracts : clock (accumulated hs ha ht).metricMean = line hs ha ht := by
  funext i
  rw [← invert (line hs ha ht) i]
  unfold clock extract
  dsimp only
  rw [joint_spacing hs ha ht i (i+1) (by omega),joint_spacing hs ha ht i (i+2) (by omega),
    joint_spacing hs ha ht (i+1) (i+2) (by omega)]

theorem fits : Fits (clock (accumulated hs ha ht).metricMean) a t :=
  (extracts hs ha ht).symm ▸ lines_fit hs ha ht

theorem reference (hr : 0 < r) :
    clock (accumulated hs ha ht).metricMean = clock (accumulated hr ha ht).metricMean := by
  rw [extracts,extracts]
  exact funext (preparation hs hr ha ht)

theorem identifies (hr : 0 < r) (hb : 0 < b) (hu : 0 < u) (hne : t ≠ a)
    (h : ∀ i j, i ≠ j → spacing (accumulated hs ha ht).metricMean i j =
      spacing (accumulated hr hb hu).metricMean i j) : a = b ∧ t = u := by
  have eq : clock (accumulated hs ha ht).metricMean = clock (accumulated hr hb hu).metricMean := by
    funext i
    unfold clock extract
    dsimp only
    rw [h i (i+1) (by omega),h i (i+2) (by omega),h (i+1) (i+2) (by omega)]
  exact (fits hs ha ht).identifies ha ht hb hu hne (by rw [eq]; exact fits hr hb hu)

theorem spectral_identification (hr : 0 < r) (hb : 0 < b) (hu : 0 < u) (hne : t ≠ a)
    (hvalues : levels (accumulated hs ha ht).metricMean = levels (accumulated hr hb hu).metricMean)
    (hjoint : ∀ i j, i ≠ j → sector (accumulated hs ha ht).metricMean i j =
      sector (accumulated hr hb hu).metricMean i j) : a = b ∧ t = u := by
  refine identifies hs ha ht hr hb hu hne fun i j hij => ?_
  rw [spacing,spacing,hvalues,hjoint _ _ hij]

#print axioms extracts
#print axioms fits
#print axioms reference
#print axioms identifies
#print axioms spectral_identification
end Charges
end ADM.Gowdy.Operator.Spectrum
