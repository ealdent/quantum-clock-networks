import TorusCanonicalModeConditional

/-! # Four actual digitized tests identify the same evolution -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
def data (β : ScaleTT.Frame) (u : ℂ × ℂ) (t h : ℝ) :=
  G.decode (pairRead R β u t G.point h) (pairRead R β u t (G.point+G.point) h)

/-- The four flags have nonempty selections and their reconstruction
converges to the same inferred matrix as the ideal code. -/
theorem recover (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, active R β u t G.point h ∧
      active R β u t (G.point+G.point) h) ∧
    Tendsto (data R β u t) (𝓝[>] (0:ℝ)) (𝓝 (densityAt 1 s c t u)) := by
  have hc : Continuous (fun z : ℂ × ℂ => G.decode z.1 z.2) := by
    unfold Geometry.decode decodeReadings
    exact (decode_cont _ _).comp
      (f:=fun z : ℂ × ℂ => (z.1 / baseline q G.component G.point G.strength,
        z.2 / baseline q G.component (G.point+G.point) G.strength)) (by fun_prop)
  obtain ⟨hp,hf⟩ := pairRead_converges (G:=G) R hm hu ht G.quiet
  obtain ⟨hq,hg⟩ := pairRead_converges (G:=G) R hm hu ht G.quiet.double
  refine ⟨hp.and hq,?_⟩
  rw [← G.recovers hu s c t]
  have hl := (hc.tendsto (G.target s c t u G.point,G.target s c t u (G.point+G.point))).comp
    (hf.prodMk_nhds hg)
  exact hl

theorem finite_entry (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) (i j : Fin 2) :
    Tendsto (fun h => matrixOf (data R β u t h) i j)
      (𝓝[>] (0:ℝ)) (𝓝 (inferred R β u t i j)) := by
  rw [inferred_eq R hm hu ht]
  exact ((matrix_cont i j).tendsto _).comp (recover R hm hu ht).2

theorem finite_identifies (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) :
    matrixOf (limUnder (𝓝[>] (0:ℝ)) (data R β u t)) = inferred R β u t := by
  rw [(recover R hm hu ht).2.limUnder_eq,inferred_eq R hm hu ht]

#print axioms recover
#print axioms finite_entry
#print axioms finite_identifies

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
