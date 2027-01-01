import ExpandingFourthCross
import ExpandingFourthWeight
import HalfDomain

/-! # Curvature-square conformal variation by polarization of the ADM symbol

The cyclic symbol identity and the pure curvature cross identity account for
all boundary terms. Both proper lapse profiles are fixed during variation.
-/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

theorem commute_trace (N M : R) :
    pairAt N volume (pairAt M (ofLabel A₀) (ofLabel A₀)) =
      pairAt M volume (pairAt N (ofLabel A₀) (ofLabel A₀)) := by
  have e := sym3 N M volume (ofLabel A₀) (ofLabel A₀)
  rw [HJ.sym M (ofLabel A₀) volume,HJ.sym N (ofLabel A₀) volume,
    principal_pair,principal_pair,map_smul,map_smul,
    pure_cross N M ricci_geom Response.static_curvature] at e
  exact add_right_cancel (add_right_cancel e)

theorem trace_identity (N : R) :
    pairAt N volume (ofLabel density) =
      (1/8:ℝ) • ofLabel (γ N A₀ A₀) := by
  rw [density,← pairAt_label,commute_trace,trace_pair,square_weight,pairAt_label]
  module

theorem proper_variation (N : R) :
    ofLabel (Conformal.Z (region.constant N) density) =
      -ofLabel (region.constant N * density) := by
  have e := trace_identity N
  rw [proper_trace,← Half.gamma_freeze] at e
  calc
    _ = (-8:ℝ) • ((-1/8:ℝ) • ofLabel (Conformal.Z (region.constant N) density)) := by module
    _ = _ := by rw [e,density]; module

/-- The first derivative can now be evaluated on any local smearing.
Spatial derivatives of the smearing were retained in the trace proof. -/
theorem variation (f : L) :
    ofLabel (Conformal.Z f density) = -ofLabel (f*density) := by
  apply Subtype.ext
  funext z
  have e := congrFun (congrArg Subtype.val (proper_variation (region.read z f))) z
  change avg (region.read z (Conformal.Z (region.constant (region.read z f)) density)) =
    -avg (region.read z (region.constant (region.read z f)*density)) at e
  change avg (region.read z (Conformal.Z f density)) = -avg (region.read z (f*density))
  rw [Conformal.avg_Z,Conformal.read_field,map_mul,Region.read_const] at e
  rw [Conformal.avg_Z,Conformal.read_field,map_mul]
  simpa only [Region.read_const] using e

theorem trace_half (r : R) :
    ofLabel (Half.halfGamma r metric.v density) =
      (1/8:ℝ) • ofLabel (Half.halfGamma r A₀ A₀) := by
  apply Subtype.ext
  funext z
  have e := congrFun (congrArg Subtype.val (trace_identity (r * region.read z Half.factor))) z
  rw [volume,pairAt_label] at e
  change v₀ z (Half.halfGamma r metric.v density) = (1/8:ℝ) * v₀ z (Half.halfGamma r A₀ A₀)
  rw [Half.halfGamma_at,Half.halfGamma_at]
  exact e

#print axioms commute_trace
#print axioms trace_identity
#print axioms proper_variation
#print axioms variation
#print axioms trace_half
end ADM.Quantum.Response.Fourth
