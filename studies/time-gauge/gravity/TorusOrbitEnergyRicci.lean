import TorusOrbitEnergyTrace

/-! # A quadratic bound on the actual scalar curvature -/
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
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


theorem core_ricci (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => ricci chart (Quantum.g (u.core d)).G i j) := by
  have h : JetBound s a 7 (fun d => ricciDrift (Quantum.g (u.core d)).G i j) :=
    JetBound.sum _ fun k _ => (core_G w k i j).d k
  exact (((ricci_residual w i j).mono (show 7 ≤ 14 by decide)).add h).congr
    (fun _ _ => sub_add_cancel _ _)

theorem ricci_drift_diag (G : Connection R) :
    (∑ i, ricciDrift G i i) = ∑ k, chart.d k (diag (G k)) := by
  simp only [ricciDrift,diag,map_sum]
  rw [Finset.sum_comm]

theorem core_ricci_trace (w : Window u a) :
    JetBound s a 14 (fun d => pair delta (ricci chart (Quantum.g (u.core d)).G)) := by
  have h := JetBound.sum (A:=fun d i => ricci chart (Quantum.g (u.core d)).G i i -
    ricciDrift (Quantum.g (u.core d)).G i i) Finset.univ fun i _ => ricci_residual w i i
  have hs := JetBound.sum (A:=fun d k => chart.d k (diag ((Quantum.g (u.core d)).G k)))
    Finset.univ fun k _ => (core_diag w k).d k
  apply (h.add hs).congr
  intro d _
  rw [pair_delta,Finset.sum_sub_distrib,ricci_drift_diag,sub_add_cancel]
  rfl

theorem core_scalar (w : Window u a) :
    JetBound s a 14 (fun d => (Quantum.g (u.core d)).ric) := by
  have h := pair_jets (A:=fun d => (Quantum.g (u.core d)).b - (delta : Tensor R))
    (B:=fun d => ricci chart (Quantum.g (u.core d)).G) (core_b_small w) (core_ricci w)
  apply (h.add (core_ricci_trace w)).congr
  intro d _
  rw [sub_pair,sub_add_cancel]
  rfl

#print axioms core_ricci
#print axioms core_ricci_trace
#print axioms core_scalar
end ADM.Quantum.Osgood
