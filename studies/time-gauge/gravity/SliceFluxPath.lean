import SliceFluxIntegratedError

/-! # Strong differentiability along general smooth spatial paths -/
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
variable {U : ℝ → R} {F : ℝ → Data} {M : R} {A : Data}

/-- No affine dependence on the path parameter, and no velocity field
    in a neighborhood of zero, is required. -/
theorem sample_path (h : Spacelike (U 0)) (hu : JetVariation U M) (hf : Rows F A) (x : Core) :
    HasDerivAt (fun s : ℝ => sample (U s) (F s) x)
      (sample (U 0) (tangentDensity (U 0) M (F 0) A) x) 0 := by
  let V := fun s : ℝ => U 0 + s • M
  let G := fun s : ℝ => F 0 + s • A
  have hv : JetVariation V M := JetVariation.line _ _
  have hg : Rows G A := Rows.line _ _
  have v0 : V 0 = U 0 := by simp [V]
  have g0 : G 0 = F 0 := by simp [G]
  have hd : Vanishes (fun s => F s - G s) :=
    ⟨by rw [g0,sub_self],by simpa only [sub_self] using hf.sub hg⟩
  have hj : JetVariation (fun s => U s - V s) 0 := by
    simpa only [sub_self] using hu.sub hv
  have hp := integrated_error hv hg (by rw [v0]; exact h) hj (by rw [v0,sub_self]) hd x
  simp only [add_sub_cancel] at hp
  have hr := sample_affine h M (F 0) A x
  rw [hasDerivAt_iff_tendsto_slope_zero] at hr ⊢
  have hc := (tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℝ)}ᶜ) hp).add hr
  rw [zero_add] at hc
  refine hc.congr' ?_
  filter_upwards with s
  simp only [zero_add,V,G,_root_.zero_smul,add_zero,← smul_add,sub_add_sub_cancel]
#print axioms sample_path

end ADM.Slice.GraphFlux
