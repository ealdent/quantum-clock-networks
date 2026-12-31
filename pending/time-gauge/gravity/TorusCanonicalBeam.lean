import TorusCanonicalDrive
import SliceWeylLineBase

/-! # Uniform error on the same displaced vacuum at every point -/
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

open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary)
variable (S : Scan p b)

theorem Scan.displacement (l R t : ℝ) (y : X) :
    localUnitary p b l t y (S.beam R) =
      phase (l*R*S.mean y t) •
        Fock.Pulse.U S.driver S.summable_driver S.driver_zero R
          (localUnitary p b l t y (embed ground)) := by
  have hs := Fock.Pulse.exchange_sum (packet_sum p b t y) (packet_zero p b t y)
    S.summable_driver S.driver_zero (S.drive_sum t y) l R
  have heq : -(l:ℂ) * (R:ℂ) * (-Complex.I * S.mean y t) =
      ((l*R*S.mean y t : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [heq] at hs
  exact DFunLike.congr_fun hs (embed ground)

theorem Scan.displacement_gap (l R t : ℝ) (y : X) :
    ‖localUnitary p b l t y (S.beam R) - phase (l*R*S.mean y t) • S.beam R‖ =
      ‖localUnitary p b l 0 0 (embed ground) - embed ground‖ := by
  rw [S.displacement,← smul_sub,norm_smul,phase_norm,one_mul,Scan.beam,← map_sub,U_norm,
    Fock.Pulse.localUnitary_at_origin p b l t y,(Fock.ground_fixed t y).1,
    (Fock.ground_fixed t y).2]
  symm
  rw [← (Fock.spatial (-y)).norm_map
    (localUnitary p b l 0 0 (embed ground) - embed ground),
    ← Fock.Line.flow_norm (-t) ((Fock.spatial (-y)) (_ - _)),
    map_sub,map_sub,(Fock.ground_fixed (-t) (-y)).2,(Fock.ground_fixed (-t) (-y)).1]

def vacuumWidth (p : Profile δ) (b : Slot) :=
  ‖embed (ADM.Slice.Tidal.read p b 0 0 ground)‖

theorem ground_fluctuation (p : Profile δ) (b : Slot) (l : ℝ) :
    ‖localUnitary p b l 0 0 (embed ground) - embed ground‖ ≤ vacuumWidth p b * |l| := by
  let f (s : ℝ) := localUnitary p b s 0 0 (embed ground)
  have hd (s : ℝ) := U_deriv (packet_sum p b 0 0) (packet_zero p b 0 0) ground s
  have hn (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) : ‖deriv f s‖ ≤ vacuumWidth p b := by
    unfold f localUnitary
    rw [(hd s).deriv,norm_smul,Complex.norm_I,one_mul,U_norm]
    exact le_rfl
  have h := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) hn (mem_univ 0) (mem_univ l)
  rw [U_zero,ContinuousLinearMap.one_apply,sub_zero,Real.norm_eq_abs] at h
  exact h

#print axioms Scan.displacement
#print axioms Scan.displacement_gap
#print axioms ground_fluctuation

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
