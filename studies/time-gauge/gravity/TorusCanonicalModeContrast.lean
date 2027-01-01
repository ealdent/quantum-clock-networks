import TorusCanonicalModeMotion

/-! # Nonoverlapping clock bins resolve coherent evolution -/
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
/-- The same incoming state and four settings distinguish every
    sufficiently close distinct pair with one reading fixed. The
    permissible parameter and the margin can depend on the pair. -/
theorem local_contrast (hc : c ≠ 0) (hm : Pair.Matched s β)
    {u : ℂ × ℂ} (hu : u ∈ amplitudes) {t : ℝ} (ht : |t| < a)
    (hco : coherence u ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[≠] t, |r| < a ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Disjoint (cell R r h) (cell R t h) ∧
      (active R β u r G.point h ∧ active R β u r (G.point+G.point) h) ∧
      (active R β u t G.point h ∧ active R β u t (G.point+G.point) h) ∧
      e < ‖matrixOf (data R β u r h) 0 1 - matrixOf (data R β u t h) 0 1‖ := by
  filter_upwards [change_near R hc hm hu ht hco] with r hr
  obtain ⟨hr,hn⟩ := hr
  have hnr : r ≠ t := fun e => hn (by rw [e])
  have hgap := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hl := ((finite_entry R hm hu hr 0 1).sub (finite_entry R hm hu ht 0 1)).norm
  refine ⟨hr,_,half_pos hgap,?_⟩
  have hsmall := R.radius_rate.1.eventually
    (gt_mem_nhds (half_pos (abs_pos.mpr (sub_ne_zero.mpr hnr))))
  filter_upwards [hsmall,(recover R hm hu hr).1,(recover R hm hu ht).1,
    hl.eventually (lt_mem_nhds (half_lt_self hgap))] with h hd hp hq he
  refine ⟨Set.disjoint_left.mpr ?_,hp,hq,he⟩
  rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  change R.radiusAt h < |r-t|/2 at hd
  rcases le_total r t with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd
    linarith only [hd,h₂,h₃]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
  linarith only [hd,h₁,h₄]

#print axioms local_contrast

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
