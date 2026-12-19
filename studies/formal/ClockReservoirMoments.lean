import Formal.ClockReservoirParabola

/-!
The ladder amplitudes are symmetric about the midpoint.
Two more finite differences give the centered first
and second moments without a continuum approximation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

def level (s k : ℝ) := k+1-s/2
def width (s : ℝ) := adjacent s * (s^2 + 5) / 28

omit [NeZero n] in
theorem sum_center :
    ∑ i : Fin n, height (step n) i.val ^ 2 * level (step n) i.val = 0 := by
  let s := step n
  let g (k : ℝ) := k*(k-s)*(k+1)*(k-s+1)*(-2*s*k-s+2*k^2+2*k-1)/12
  refine (telescope n (fun i => height s i ^ 2 * level s i) g (by simp [g]) ?_).trans ?_
  · intro k; unfold height level g; ring
  unfold g s step; ring

omit [NeZero n] in
theorem sum_width :
    ∑ i : Fin n, height (step n) i.val ^ 2 * level (step n) i.val ^ 2 =
      width (step n) := by
  let s := step n
  let g (k : ℝ) := k*(k+1)*
    (70*s^4*k + 35*s^4 - 315*s^3*k^2 - 315*s^3*k +
      546*s^2*k^3 + 819*s^2*k^2 + 91*s^2*k - 91*s^2 -
      420*s*k^4 - 840*s*k^3 - 210*s*k^2 + 210*s*k +
      120*k^5 + 300*k^4 + 120*k^3 - 120*k^2 - 20*k + 20)/840
  refine (telescope n (fun i => height s i ^ 2 * level s i ^ 2) g (by simp [g]) ?_).trans ?_
  · intro k; unfold height level g; ring
  unfold g width adjacent s step; ring

def matchRate (n : ℕ) := 1 - 5/(step n ^ 2+1)
def spread (n : ℕ) := matchRate n * (step n ^ 2+5)/28
theorem range_match : matchRate n ∈ Set.Icc (0:ℝ) 1 := by
  have a : (5:ℝ) ≤ step n ^ 2 + 1 := by nlinarith only [large n]
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr a),sub_le_self _ (by positivity)⟩

omit [NeZero n] in
theorem raw_match : adjacent (step n) = mass (step n)*matchRate n := by
  unfold adjacent mass matchRate
  field_simp
  ring
omit [NeZero n] in
theorem raw_width : width (step n) = mass (step n)*spread n := by
  rw [width,raw_match,spread];ring

end ClockNetwork.Reservoir
