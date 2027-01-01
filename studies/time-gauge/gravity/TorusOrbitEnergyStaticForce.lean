import TorusOrbitEnergyStaticSolution

/-! # Actual Euler derivatives at the static anisotropic center -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

open EinsteinKinetic (T_scale T_scaleR scaled_q)
open LatticeReduced (scaled_w)

theorem offset_K_taylor (M : Margin u a e) (i j : I) :
    TaylorJet s a (fun d => u.K (offset e d) i j) :=
  ((K_taylor M.window i j).scale 2).congr (fun d hd => by rw [M.K_offset hd]; rfl)

theorem offset_position (M : Margin u a e) (i j : I) :
    TaylorJet s a (fun d => (Quantum.g (u.z (offset e d))).q i j) := by
  apply ((offset_q_taylor M i j).exp 2).congr
  intro d _
  rw [Atlas.z,scaled_q,EinsteinKinetic.size,← T_scale]
  rfl

theorem offset_invVolume (M : Margin u a e) :
    TaylorJet s a (fun d => (Quantum.g (u.z (offset e d))).w) := by
  apply ((offset_w_taylor M).exp (-3)).congr
  intro d _
  rw [Atlas.z,scaled_w,neg_mul,T_scaleR]
  rfl

theorem offset_momentum (M : Margin u a e) (b : Gauge u) (i j : I) :
    TaylorJet s a (fun d => b.momentum (offset e d) i j) :=
  dyadic_momentum (z:=fun d => u.z (offset e d)) (P:=fun d => u.P (offset e d))
    (N:=fun d => b.N (offset e d)) (X:=fun d => b.shift (offset e d)) c
    (fun _ => u.sym _) (offset_position M) (offset_invVolume M)
    (fun k l => (offset_P_half M k l).taylor (by decide))
    (offset_N_taylor M b) (fun k => ((gauge_half M b).2 k).taylor (by decide)) i j

theorem offset_force (M : Margin u a e) (b : Gauge u) (i j : I) :
    TaylorJet s a (fun d => b.canonicalMomentum (offset e d) i j) := by
  apply (((offset_momentum M b i j).exp 2).add ((offset_K_taylor M i j).scale 2)).congr
  intro d hd
  rw [Gauge.canonicalMomentum,u.K_eq (M.inside hd)]
  rfl

#print axioms offset_momentum
#print axioms offset_force
end ADM.Quantum.Osgood
