import ScaleTTWidthField

/-! # The cubic remains large in a uniform neighborhood of matching -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000

variable {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : waveSites n hn ⊆ S)
  (b : Frame) (r : ℝ)

/-- The real coefficient probed by the complex creation direction. -/
def widthCubic : ℝ :=
  let x := waveCoord hn hS 1 1 1
  kineticCubic (field x) (dual r (field (waveMomentum b x))) + curvatureCubic (field x)

/-- Quantitative stability of the signed cubic at arbitrary error size.
Only the kinetic part depends on the frame. -/
theorem width_cubic_error {d : ℝ} (hb : ∀ i ∈ waveSites n hn, |b.widthDrift r i| ≤ d) :
    |widthCubic hn hS b r - (-1103/100 * (n:ℝ)^2)| ≤ 972 * d * (12*(n:ℝ) + 6*d) := by
  let X := waveSum n 1 1 1
  let P := dual r (field (waveMomentum b (waveCoord hn hS 1 1 1)))
  let Q := waveSum n (3 * (n:ℝ) / 2) (4 * (n:ℝ) / 2) (5 * (n:ℝ) / 2)
  have hx : WidthBound X 3 := (WidthBound.wave n 1 1 1).mono (by norm_num)
  have hq : WidthBound Q (6*(n:ℝ)) := by
    apply (WidthBound.wave _ _ _ _).mono
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  have hd : WidthBound (P-Q) (6*d) := width_momentum_error b r hn hS hb
  have hp : WidthBound P (6*d + 6*(n:ℝ)) := by
    simpa only [sub_add_cancel] using hd.add hq
  have he : kineticCubic X Q + curvatureCubic X = -1103/100 * (n:ℝ)^2 := by
    simpa only [one_mul] using cubic_waveSum hn 1 1 1
  have hv : widthCubic hn hS b r = kineticCubic X P + curvatureCubic X := by
    unfold widthCubic
    dsimp only
    rw [field_waveCoord]
  rw [hv,← he,add_sub_add_right_eq_sub]
  exact (hx.kinetic_sub hp hq hd).trans_eq (by ring)

/-- In this neighborhood the full cubic retains its sign and at least
eight units of its original coefficient 1103/100. -/
theorem width_cubic_near
    (hb : ∀ i ∈ waveSites n hn, |b.widthDrift r i| ≤ (n:ℝ)/5000) :
    widthCubic hn hS b r ≤ -8 * (n:ℝ)^2 := by
  have he := (abs_le.mp (width_cubic_error hn hS b r hb)).2
  linarith only [he,sq_nonneg (n:ℝ)]

#print axioms width_cubic_error
#print axioms width_cubic_near

end ADM.Quantum.ScaleTT
