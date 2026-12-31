import TorusCanonicalModeFrame

/-! # One finite occupation isometry encodes the entire signal space -/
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
variable (D L)

def injection (i m : ℕ) : Fock.Space →ₗᵢ[ℂ] ↥neutral :=
  (((dial s c (D.sites i) 0).toLinearIsometry.comp (code J i)).comp
    (Measurement.align s c)).comp
      { toLinearMap := (L.scan.write (displacement m)).toLinearMap
        norm_map' := L.scan.write_norm _ }

def pair (i m : ℕ) :
    Frame2 (injection D L i m (embed ground)) (injection D L i m F.vector) m :=
  Classical.choice (by
    let W := injection D L i m
    have h : ⟪W (embed ground),W F.vector⟫_ℂ = 0 := by
      rw [W.inner_map_map,← inner_conj_symm,
        show ⟪F.vector,embed ground⟫_ℂ = 0 from Fock.one_ground F.allowed,map_zero]
    obtain ⟨e,hes,f,hfs,hen,hfn,h₁,h₂,h₃⟩ :=
      finite_pair ((W.norm_map _).trans Fock.ground_norm)
        ((W.norm_map _).trans F.unit) h
        (show 0 < 1 / ((m:ℝ)+1) by positivity)
    exact ⟨⟨e,f,hes,hfs,hen,hfn,h₁,h₂,h₃⟩⟩)

variable {D L}
def prepare (u : ℂ × ℂ) (h : ℝ) : ↥neutral :=
  (pair G.line D L (P.level h) (R.size h)).send u

theorem sparse (u : ℂ × ℂ) (h : ℝ) : prepare R u h ∈ particles := Frame2.sparse _ _

theorem pairing (u v : ℂ × ℂ) (h : ℝ) :
    ⟪prepare R u h,prepare R v h⟫_ℂ = conj u.1 * v.1 + conj u.2 * v.2 :=
  Frame2.pairing _ _ _

theorem normalized {u : ℂ × ℂ} (hu : u ∈ amplitudes) (h : ℝ) :
    ‖prepare R u h‖ = 1 := Frame2.unit _ hu

theorem close {u : ℂ × ℂ} (hu : u ∈ amplitudes) (h : ℝ) :
    ‖R.prep (state G.line u) h - prepare R u h‖ ≤ 2 / ((R.size h:ℝ)+1) := by
  rw [Protocol.prep,state,map_add,map_smul,map_smul]
  exact (pair G.line D L (P.level h) (R.size h)).near hu

#print axioms sparse
#print axioms pairing
#print axioms normalized
#print axioms close

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
