import TorusQuantumCutoff

/-! # A global smooth Hermitian matrix for the shear-extended chart

The chart centered at each scale supplies a representative. On a neighborhood
of any scale the entire matrix equals that of any available fixed chart.
The construction does not require a radius uniform in scale or cutoff.
-/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {S T : Finset Site} {s t c r : ℝ} (b : ScaleTT.Frame) (ρ : Width)

variable (hc : c ≠ 0)

def chartAt (S : Finset Site) (r : ℝ) : TorusModuli.Chart S r c :=
  Classical.choice (TorusModuli.chart_exists S r hc)

def globalMatrix (S : Finset Site) (r : ℝ) : Occ S → Occ S → ℂ :=
  matrix b ρ (chartAt hc S r) r

theorem global_eq (u : TorusModuli.Chart S s c)
    (hu : Inside s u.t ((r,0,0) : Input S)) (μ ν : Occ S) :
    globalMatrix b ρ hc S r μ ν = matrix b ρ u r μ ν :=
  matrix_independent b ρ _ u (chartAt hc S r).near.self_of_nhds hu μ ν

/-- The agreement near a scale holds simultaneously for every occupation. -/
theorem global_germ (u : TorusModuli.Chart S s c)
    (hu : Inside s u.t ((r,0,0) : Input S)) :
    globalMatrix b ρ hc S =ᶠ[𝓝 r] matrix b ρ u := by
  have he : ∀ᶠ y in 𝓝 r, Inside s u.t ((y,0,0) : Input S) :=
    (show Continuous (fun y : ℝ => ((y,0,0) : Input S)) by fun_prop).continuousAt.eventually hu.nhds
  filter_upwards [he] with y hy
  exact funext fun μ => funext fun ν => global_eq b ρ hc u hy μ ν

theorem global_smooth (S : Finset Site) (μ ν : Occ S) :
    ContDiff ℝ ∞ (fun r => globalMatrix b ρ hc S r μ ν) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro r
  let u := chartAt hc S r
  have hu := u.near.self_of_nhds
  apply (matrix_smooth b ρ u hu μ ν).congr_of_eventuallyEq
  filter_upwards [global_germ b ρ hc u hu] with y hy
  exact congrFun (congrFun hy μ) ν

theorem global_hermitian (S : Finset Site) (r : ℝ) (μ ν : Occ S) :
    globalMatrix b ρ hc S r μ ν = conj (globalMatrix b ρ hc S r ν μ) :=
  matrix_hermitian b ρ (chartAt hc S r) (chartAt hc S r).near.self_of_nhds μ ν

theorem global_sector (S : Finset Site) (r : ℝ) (μ ν : Occ S)
    (hne : globalMatrix b ρ hc S r μ ν ≠ 0) : momentum μ = momentum ν :=
  matrix_sector b ρ (chartAt hc S r) (chartAt hc S r).near.self_of_nhds hne

@[simp] theorem global_zero (S : Finset Site) (r : ℝ) : globalMatrix b ρ hc S r 0 0 = 0 :=
  matrix_zero b ρ _ (chartAt hc S r).near.self_of_nhds

theorem global_cutoff (k : S ⊆ T) (r : ℝ) (μ ν : Occ S) :
    globalMatrix b ρ hc T r (μ.map (modeIn k)) (ν.map (modeIn k)) =
      globalMatrix b ρ hc S r μ ν :=
  matrix_cutoff b ρ (chartAt hc S r) (chartAt hc T r) k
    (chartAt hc S r).near.self_of_nhds (chartAt hc T r).near.self_of_nhds μ ν

theorem global_wave_at (v : LatticeChart.Chart S s c)
    (hv : LatticeChart.Inside s v.t ((r,0,0) : LatticeChart.Input S))
    (μ ν : ScaleTT.Occ S) :
    globalMatrix b ρ hc S r (μ.map Sum.inr) (ν.map Sum.inr) = ScaleTT.matrix b v r μ ν :=
  matrix_wave b ρ (chartAt hc S r) v (chartAt hc S r).near.self_of_nhds hv μ ν

theorem global_wave (v : LatticeChart.Chart S r c) (μ ν : ScaleTT.Occ S) :
    globalMatrix b ρ hc S r (μ.map Sum.inr) (ν.map Sum.inr) = ScaleTT.matrix b v r μ ν :=
  global_wave_at b ρ hc v v.near.self_of_nhds μ ν

theorem global_wave_germ (v : LatticeChart.Chart S s c)
    (hv : LatticeChart.Inside s v.t ((r,0,0) : LatticeChart.Input S)) :
    (fun y (μ ν : ScaleTT.Occ S) => globalMatrix b ρ hc S y (μ.map Sum.inr) (ν.map Sum.inr))
      =ᶠ[𝓝 r] ScaleTT.matrix b v := by
  have he : ∀ᶠ y in 𝓝 r, LatticeChart.Inside s v.t ((y,0,0) : LatticeChart.Input S) :=
    (show Continuous (fun y : ℝ => ((y,0,0) : LatticeChart.Input S)) by
      fun_prop).continuousAt.eventually hv.nhds
  filter_upwards [he] with y hy
  exact funext fun μ => funext fun ν => global_wave_at b ρ hc v hy μ ν

#print axioms global_germ
#print axioms global_smooth
#print axioms global_hermitian
#print axioms global_sector
#print axioms global_zero
#print axioms global_cutoff
#print axioms global_wave
#print axioms global_wave_germ

end ADM.Quantum.TorusQuantum
