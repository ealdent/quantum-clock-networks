import ScaleTTWaveValue

/-! # A cubic witness at every positive lattice scale

The six-site regulator may be enlarged arbitrarily. The witness uses
the two catalog polarizations on each forward ray and only the cosine
quadrature. Its value is independent of the scale parameter r. -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : waveSites n hn ⊆ S)
  (b : Frame) (r : ℝ)

/-- The complete cubic on the three real amplitudes. Calibration is local
to the six sites, including when the chart has additional oscillators. -/
theorem wave_value
    (h : ∀ i ∈ waveSites n hn, b.width i ^ 2 = Real.exp (2*r) * LatticeTT.freq i.1.val / 2)
    (a d e : ℝ) :
    let x := waveCoord hn hS a d e
    let p := waveMomentum b x
    kineticCubic (field x) (dual r (field p)) + curvatureCubic (field x) =
      a*d*e * (-1103/100 * (n:ℝ)^2) := by
  dsimp only
  rw [wave_dual hn hS b r h,field_waveCoord,cubic_waveSum hn]

include hS in
/-- The unit-amplitude witness is supported on the indicated six sites. -/
theorem wave_witness
    (h : ∀ i ∈ waveSites n hn, b.width i ^ 2 = Real.exp (2*r) * LatticeTT.freq i.1.val / 2) :
    ∃ x p : Coord S, (∀ i j, p i j = b.width i.val ^ 2 * x i j) ∧
      (∀ i : ↥S, i.val ∉ waveSites n hn → ∀ j, x i j = 0 ∧ p i j = 0) ∧
      kineticCubic (field x) (dual r (field p)) + curvatureCubic (field x) =
        -1103/100 * (n:ℝ)^2 := by
  let x := waveCoord hn hS 1 1 1
  refine ⟨x,waveMomentum b x,fun _ _ => rfl,?_,?_⟩
  · intro i hi j
    have hu (k : ↥S) (hk : k.val ∈ waveSites n hn) : unitCoord k 1 i j = 0 := by
      have ne : i ≠ k := fun e => hi (e.symm ▸ hk)
      simp [unitCoord,ne]
    have hx : x i j = 0 := by
      simp (disch := simp [mem_waveSites hn,waveRay₁,waveRay₂,waveRay₃]) only
        [x,waveCoord,rayCosine,Pi.add_apply,Pi.smul_apply,hu,smul_zero,add_zero]
    exact ⟨hx,show b.width i.val ^ 2 * x i j = 0 by rw [hx,mul_zero]⟩
  · simpa only [one_mul] using wave_value hn hS b r h 1 1 1

include hS in
/-- Every calibrated frame has a nonzero cubic test in every regulator
containing the scaled triangle. -/
theorem wave_nonzero
    (h : ∀ i : Site, b.width i ^ 2 = Real.exp (2*r) * LatticeTT.freq i.1.val / 2) :
    ∃ x p : Coord S, (∀ i j, p i j = b.width i.val ^ 2 * x i j) ∧
      kineticCubic (field x) (dual r (field p)) + curvatureCubic (field x) ≠ 0 := by
  obtain ⟨x,p,hp,_,hv⟩ := wave_witness hn hS b r (fun i _ => h i)
  refine ⟨x,p,hp,?_⟩
  rw [hv]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))

#print axioms wave_value
#print axioms wave_witness
#print axioms wave_nonzero

end ADM.Quantum.ScaleTT
