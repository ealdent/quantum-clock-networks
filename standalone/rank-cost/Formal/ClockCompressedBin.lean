import Formal.ClockCompressedCopy

/-!
Use one vector for each distinct input energy. Every product
amplitude is strictly positive before the grouping, even for n = 1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Grouped
variable (n : ℕ) [NeZero n] (a : ℝ)
def price := Reservoir.fuel n (Spectrum.scaledLevels a) (5*a/2)
abbrev Bin := Set.range (price n a)
def tag : Store n → Bin n a := Set.rangeFactorization (price n a)

omit [NeZero n] in
theorem onto : Function.Surjective (tag n a) := by
  rintro ⟨x,y,rfl⟩
  exact ⟨y,rfl⟩

theorem nonzero (k : Fin n) : Reservoir.wave n k ≠ 0 := by
  have h : 0 < Reservoir.height (Reservoir.step n) k.val := by
    unfold Reservoir.height Reservoir.step
    have l : (k.val : ℝ) < n := by exact_mod_cast k.isLt
    exact mul_pos (by positivity) (sub_pos.mpr (by linarith))
  exact Complex.ofReal_ne_zero.mpr (div_pos h (Real.sqrt_pos.mpr (Reservoir.mass_pos n))).ne'

theorem full (y : Store n) : (reference n a).state y ≠ 0 := by
  change ∏ i, Reservoir.wave n (y i) ≠ 0
  exact prod_ne_zero_iff.mpr fun i _ => nonzero n (y i)

def packed : Reference (Bin n a) :=
  reduce (tag n a) (reference n a).state Subtype.val (reference n a).normalized

def embed : Copy (packed n a) (reference n a) :=
  representation (tag n a) Subtype.val _ (full n a) rfl (onto n a)

theorem variance : (packed n a).variance = Reservoir.spread n * (89*a^2) :=
  (embed n a).same_variance.trans (Grouped.variance n a)

omit [NeZero n] in
theorem no_larger : Fintype.card (Bin n a) ≤ n^28 :=
  (Fintype.card_le_of_surjective _ (onto n a)).trans_eq (dimension n)

end ClockNetwork.Compressed
