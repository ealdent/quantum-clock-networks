import SliceFluxFraction

/-! # Uniformly small quantum responses along paths of remainders -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Core)
variable {U V : ℝ → R} {F G : ℝ → Data} {M : R} {A : Data}

/-- Every speed of interpolation is allowed, including discontinuous choices. -/
theorem path_error (hu : JetVariation U M) (hf : Rows F A) (h : Spacelike (U 0))
    (hv : JetVariation V 0) (hz : V 0 = 0) (hg : Vanishes G) (x : Core)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 0, ∀ u ∈ Icc (0:ℝ) 1,
      ‖s⁻¹ • sample (U s + u • V s)
        (tangentDensity (U s + u • V s) (V s) (F s + u • G s) (G s)) x‖ < ε := by
  apply along_unit
  intro t ht
  let W := fun s => U s + t s • V s
  have hw : JetVariation W M := by
    simpa only [add_zero,W] using hu.add (jet_fraction hv hz ht)
  have hs : Spacelike (W 0) := by simpa only [W,hz,smul_zero,add_zero] using h
  have hb := ((hf.add (hg.fraction ht).rows).inverse hw hs).smul hv
  have hl : Vanishes (fun s => V s • inverseAt (W s) (F s + t s • G s)) := by
    refine ⟨by rw [hz,_root_.zero_smul],?_⟩
    simpa only [hz,_root_.zero_smul,add_zero] using hb
  have hd : Vanishes (fun s => tangentDensity (W s) (V s) (F s + t s • G s) (G s)) := by
    refine ⟨by rw [tangentDensity,hz,_root_.zero_smul,curl_zero,hg.at_zero,add_zero],?_⟩
    simpa only [add_zero,tangentDensity] using hg.rows.add hl.curl.rows
  exact (hd.slope_sample hw hs x).norm.eventually (gt_mem_nhds (by simpa using he))

theorem sample_at (N : R) (F G : Data) (x : Core) {s : ℝ} (h : Spacelike (T+s • N)) :
    HasDerivAt (fun t : ℝ => sample (T+t • N) (F+t • G) x)
      (sample (T+s • N) (tangentDensity (T+s • N) N (F+s • G) G) x) s := by
  have hd := sample_affine h N (F+s • G) G x
  rw [← sub_self s] at hd
  have ht := hd.comp_sub_const s s
  convert ht using 1
  funext t
  simp only [add_assoc,← add_smul,show s+(t-s)=t by ring]
#print axioms path_error
#print axioms sample_at

end ADM.Slice.GraphFlux
