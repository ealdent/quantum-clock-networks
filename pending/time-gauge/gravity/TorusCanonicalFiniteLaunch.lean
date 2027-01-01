import TorusCanonicalRecord
import TorusBoundaryFinite

/-! # Normalized finite neutral preparations approximate the ideal launch -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open TorusAtlas.Clip.Boundary (particles particles_dense)

theorem normalize_near {x : ↥neutral} (hx : ‖x‖ = 1) (he : 0 < ε) :
    ∃ v ∈ particles, ‖v‖ = 1 ∧ ‖x-v‖ < ε := by
  obtain ⟨y,hy,hδ⟩ := Metric.mem_closure_iff.mp (particles_dense x)
    (min (ε/2) 1) (by positivity)
  rw [dist_eq_norm,lt_min_iff] at hδ
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (fun e => by
    have hh := hδ.2
    rwa [e,sub_zero,hx,lt_self_iff_false] at hh)
  let z : ℂ := (‖y‖:ℂ)⁻¹
  refine ⟨z • y,particles.smul_mem _ hy,?_,?_⟩
  · rw [norm_smul,show ‖z‖ = ‖y‖⁻¹ by
      unfold z; rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn],
      inv_mul_cancel₀ hn.ne']
  have heq : ‖y - z • y‖ = |‖x‖ - ‖y‖| := by
    rw [show y-z • y = (1-z) • y by rw [sub_smul,one_smul],norm_smul,hx]
    unfold z
    rw [← Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs, ]
    conv_lhs => rhs; rw [← abs_of_pos hn]
    rw [← abs_mul]
    rw [sub_mul,inv_mul_cancel₀ hn.ne',one_mul,abs_sub_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans_lt ?_
  rw [heq]
  linarith only [abs_norm_sub_norm_le x y,hδ.1]

#print axioms normalize_near

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
