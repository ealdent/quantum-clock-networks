import TorusCanonicalCommutator
import TorusCanonicalFixed
import TorusCanonicalTidal
import SliceWeylBounded

/-! # Absolute conformal phase and the actual tidal packet -/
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
open ADM.Slice.LocalAction.Torus (chord)
open Smear (Profile)
open Fock (Core embed ground flow spatial)
open Fock.Bounded (Below meter_sa meter_shift meter_uniform meterBound)
open HJ.Flow (hubble)
open Weyl (proper rate_ne elapsed_eq)
open HJ.Flow.DeSitter (eta)

namespace Measurement
variable (M : Measurement s c a)
variable {δ σ : ℝ} {n N : ℕ} {x : Core} {Z : Set X}

/-- Spatial conjugation by translations, including for infinite packets. -/
theorem meter_spatial (N : ℕ) (p : Profile δ) (b : Slot) (r : ℝ) (y : X)
    (v : Fock.Space) :
    Fock.Bounded.meter N p b r y v = spatial (-y) (Fock.Bounded.meter N p b r 0 (spatial y v)) := by
  have he := Fock.Bounded.meter_cov N p b r 0 0 y (spatial y v)
  simp only [neg_zero, Fock.flow_law.zero, ContinuousLinearMap.one_apply,
    zero_add,add_zero,← Fock.spatial_add,neg_add_cancel,Fock.spatial_zero] at he
  exact he.symm

theorem meter_continuous (N : ℕ) (p : Profile δ) (b : Slot) (r : ℝ) (v : Fock.Space) :
    Continuous (fun y : X => Fock.Bounded.meter N p b r y v) := by
  have hv : Continuous (fun y : X => spatial y v) :=
    Fock.spatial_joint.comp (f := fun y : X => (y,v))
      (continuous_id.prodMk (continuous_const (y := v)))
  rw [show (fun y : X => Fock.Bounded.meter N p b r y v) =
      (fun y => spatial (-y) (Fock.Bounded.meter N p b r 0 (spatial y v))) from
      funext (fun y => meter_spatial N p b r y v)]
  exact Fock.spatial_joint.comp (f := fun y : X =>
      (-y,Fock.Bounded.meter N p b r 0 (spatial y v)))
    (continuous_neg.prodMk ((Fock.Bounded.meter N p b r 0).continuous.comp hv))

/-- Absolute conformal time at the indicated chart displacement. -/
def epoch (s c t : ℝ) : ℝ := eta c (proper s c t)

theorem epoch_gap (s r t : ℝ) (hc : c ≠ 0) :
    elapsed s c t - elapsed s c r = epoch s c t - epoch s c r := by
  rw [elapsed_eq s t hc,elapsed_eq s r hc,sub_sub_sub_cancel_right]
  rfl

/-- Fix the conformal phase in the initial state, so the installed
operator can use the zero-time field at every level. -/
def align (s c : ℝ) : Fock.Space →ₗᵢ[ℂ] Fock.Space where
  toLinearMap := (Fock.flow (epoch s c 0)).toLinearMap
  norm_map' x := by
    change ‖Fock.flow (epoch s c 0) x‖ = _
    rw [← Fock.incl.norm_map,Fock.flow_apply]
    exact (Fock.time _).norm_map (Fock.incl x)

theorem aligned_meter (N : ℕ) (p : Profile δ) (b : Slot) (s t : ℝ) (hc : c ≠ 0)
    (y : X) (v : Fock.Space) :
    radiation s c t (Fock.Bounded.meter N p b 0 y) (align s c v) =
      align s c (Fock.Bounded.meter N p b (epoch s c t) y v) := by
  change (Fock.flow (-(elapsed s c t)) * Fock.Bounded.meter N p b 0 y *
    Fock.flow (elapsed s c t)) (Fock.flow (epoch s c 0) v) =
    Fock.flow (epoch s c 0) (Fock.Bounded.meter N p b (epoch s c t) y v)
  rw [meter_shift,zero_add]
  have e := Fock.Bounded.meter_cov N p b (epoch s c t) (-(epoch s c 0)) y 0 v
  simp only [neg_neg,neg_zero,Fock.spatial_zero,add_zero] at e
  rw [elapsed_eq s t hc,sub_eq_add_neg]
  exact e.symm

#print axioms meter_spatial
#print axioms meter_continuous
#print axioms epoch_gap
#print axioms aligned_meter

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
