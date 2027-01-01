import TorusCanonicalModeDecode

/-! # Local tidal measurements with an explicit inverse on the qubit -/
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

structure Geometry (S : Scan p b) (q : Profile δ') (radius : ℝ) where
  point : X
  component : Slot
  line : Line q component 1
  strength : ℝ
  first : ‖point‖ < radius
  second : ‖point+point‖ < radius
  quiet : SilentShift S point
  left : line.mode.1 ≠ S.first.mode.1
  right : line.mode.1 ≠ S.second.mode.1
  sensitivity : line.reference 0 ≠ line.reference (point+point)
  positive : 0 < strength
  short : baseline q component point strength ≠ 0
  long : baseline q component (point+point) strength ≠ 0

theorem geometry_exists (S : Scan p b) (q : Profile δ') (hr : 0 < radius) :
    Nonempty (Geometry S q radius) := by
  obtain ⟨y,d,F,h₁,h₂,hy,hl,hr',hf⟩ := silent_offsets S q hr
  have hpos : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin
  obtain ⟨l,hp,hs,hg⟩ := (hpos.and
    ((baseline_near q d y).and (baseline_near q d (y+y)))).exists
  exact ⟨⟨y,d,F,l,h₁,h₂,hy,hl,hr',hf,hp,hs,hg⟩⟩

variable {S : Scan p b} (G : Geometry S q radius)

def Geometry.target (s c t : ℝ) (u : ℂ × ℂ) (y : X) :=
  fromPair (prediction s c (state G.line u) (realMeter q G.component y G.strength) t)
    (prediction s c (state G.line u) (meter q G.component y G.strength) t)

theorem Geometry.scaled {u : ℂ × ℂ} (hu : u ∈ amplitudes) (s c t : ℝ) (y : X)
    (h : baseline q G.component y G.strength ≠ 0) :
    G.target s c t u y / baseline q G.component y G.strength =
      characteristic (population u) (coherence u * phase (1 * epoch s c t))
        (mark G.line y G.strength) := by
  unfold baseline at h
  rw [Geometry.target,pair_value,(pair_shifts G.line y G.strength).response hu,
    baseline,mul_div_cancel_left₀ _ h]

def Geometry.decode (P Q : ℂ) := decodeReadings G.line G.point G.strength P Q

theorem Geometry.recovers {u : ℂ × ℂ} (hu : u ∈ amplitudes) (s c t : ℝ) :
    G.decode (G.target s c t u G.point) (G.target s c t u (G.point+G.point)) =
      densityAt 1 s c t u := by
  rw [Geometry.decode,decodeReadings,G.scaled hu s c t _ G.short,G.scaled hu s c t _ G.long,
    mark_double,decode_exact _ _ _ _ (mark_ne _ G.positive G.sensitivity)
      (twist_nonreal _ G.sensitivity)]
  rfl

#print axioms geometry_exists
#print axioms Geometry.scaled
#print axioms Geometry.recovers

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
