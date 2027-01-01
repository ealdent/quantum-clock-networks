import GowdyProbeShots

/-! # Deterministic finite data bounds for two geometric coefficients -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open Calibration

/-- A partial ℓ¹ error, computed over exactly the modes used up to cutoff n. -/
def discrepancy (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (3*n), |f i - g i|

def elapsedRadius (a t B : ℝ) (n : ℕ) :=
  2*B / freq n + |1/a-1/t| / (8 * freq n^2)

def reciprocalRadius (B : ℝ) (n : ℕ) :=
  112 * B / triple harmonicSum n

variable {n : ℕ} {f g : ℕ → ℝ} {a t B : ℝ}

theorem partial_bound (h : discrepancy f g n ≤ B) {m : ℕ} (hm : m ≤ 3*n) :
    |partialSum f m - partialSum g m| ≤ B := by
  rw [partialSum,partialSum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun _ _ _ => abs_nonneg _)).trans h)

theorem triple_bound (h : discrepancy f g n ≤ B) :
    |triple (partialSum f) n - triple (partialSum g) n| ≤ 7*B := by
  have hn := abs_le.mp (partial_bound h (m := n) (by omega))
  have hd := abs_le.mp (partial_bound h (m := 2*n) (by omega))
  have ht := abs_le.mp (partial_bound h (m := 3*n) le_rfl)
  rw [abs_le]
  unfold triple
  constructor <;> linarith

theorem elapsed_from_entry (he : |f n - model a t n| ≤ B) :
    |Calibration.leading f n - (t-a)| ≤ elapsedRadius a t B n := by
  have hp := freq_pos n
  have hd : Calibration.leading f n - (t-a) =
      2*(f n - model a t n)/freq n + (1/a-1/t)/(8*freq n^2) := by
    unfold Calibration.leading model
    field_simp
    ring
  rw [elapsedRadius,hd]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_of_pos hp,abs_div,
    abs_of_pos (show 0 < 8*freq n^2 by positivity)]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) hp.le) le_rfl

theorem elapsed_error (hn : 0 < n) (h : discrepancy f (model a t) n ≤ B) :
    |Calibration.leading f n - (t-a)| ≤ elapsedRadius a t B n := by
  apply elapsed_from_entry
  exact (Finset.single_le_sum (f := fun i => |f i - model a t i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (show n < 3*n by omega))).trans h

theorem reciprocal_from_triple (hT : 0 < triple harmonicSum n)
    (h : |triple (partialSum f) n - triple (partialSum (model a t)) n| ≤ 7*B) :
    |subleading f n - (1/a-1/t)| ≤ reciprocalRadius B n := by
  have hd : subleading f n - (1/a-1/t) =
      16 * (triple (partialSum f) n - triple (partialSum (model a t)) n) /
        triple harmonicSum n := by
    rw [subleading,triple_model]
    field_simp
  rw [reciprocalRadius,hd,abs_div,abs_of_pos hT,abs_mul,
    abs_of_pos (show (0:ℝ) < 16 by norm_num)]
  apply div_le_div_of_nonneg_right _ hT.le
  linarith

theorem reciprocal_error (hT : 0 < triple harmonicSum n)
    (h : discrepancy f (model a t) n ≤ B) :
    |subleading f n - (1/a-1/t)| ≤ reciprocalRadius B n :=
  reciprocal_from_triple hT (triple_bound h)

theorem elapsedRadius_limit (a t B : ℝ) :
    Tendsto (elapsedRadius a t B) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 8*freq n^2) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      change freq n ≤ 8 * freq n^2
      have hp : 1 ≤ freq n := by simp [freq]
      nlinarith) freq_tendsto
  simpa only [add_zero] using
    (tendsto_const_nhds (x := 2*B) |>.div_atTop freq_tendsto).add
      ((tendsto_const_nhds (x := |1/a-1/t|)).div_atTop h)

theorem reciprocalRadius_limit (B : ℝ) :
    Tendsto (reciprocalRadius B) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop triple_diverges

#print axioms elapsed_error
#print axioms reciprocal_error
#print axioms elapsedRadius_limit
#print axioms reciprocalRadius_limit
end ADM.Gowdy.Operator.Probe
