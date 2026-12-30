import TorusOrbitEnergyEuler
import TorusOrbitEnergyGaugeSolve

/-! # Dyadic bounds for the actual reduced velocity and the physical ADM force -/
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


open EinsteinKinetic (T_scale T_scaleR scaled_q)
open LatticeReduced (scaled_w)
open TorusAtlas (Gauge)

theorem TaylorJet.shift {v : R} (hf : JetBound s a n (fun d => f d - v)) (hn : 10 ≤ n) :
    TaylorJet s a f := by
  apply ((TaylorJet.of_small (hf.mono hn)).add (TaylorJet.const v)).congr
  exact fun _ _ => sub_add_cancel _ _

theorem X_taylor (w : Window u a) (i j : I) : TaylorJet s a (fun d => u.X d i j) := by
  apply TaylorJet.of_linear (X_small w i j)
  intro t ht d hd
  rw [u.X_eq (w.inside _ (ttRay_mem ht hd)),u.X_eq (w.inside _ hd)]
  change frame (t • d.2.1) i j = _
  rw [map_smul]
  rfl

theorem K_taylor (w : Window u a) (i j : I) : TaylorJet s a (fun d => u.K d i j) := by
  apply TaylorJet.of_linear (K_small w i j)
  intro t ht d hd
  rw [u.K_eq (w.inside _ (ttRay_mem ht hd)),u.K_eq (w.inside _ hd)]
  change frame (t • d.2.2) i j = _
  rw [map_smul]
  rfl

theorem q_taylor (w : Window u a) (i j : I) :
    TaylorJet s a (fun d => (Quantum.g (u.z d)).q i j) := by
  apply (((TaylorJet.const (delta i j)).add (X_taylor w i j)).exp 2).congr
  intro d _
  rw [Atlas.z,scaled_q,u.metric,EinsteinKinetic.size,← T_scale]
  rfl

theorem w_taylor (w : Window u a) : TaylorJet s a (fun d => (Quantum.g (u.z d)).w) := by
  have hw : TaylorJet s a (fun d => (Quantum.g (u.core d)).w) :=
    TaylorJet.shift (core_w_small w) (by decide)
  apply (hw.exp (-3)).congr
  intro d _
  rw [Atlas.z,scaled_w,neg_mul,T_scaleR]
  rfl

theorem P_taylor (w : Window u a) (i j : I) : TaylorJet s a (fun d => u.P d i j) := by
  have h := TaylorJet.of_small ((Z_small w i j).mono (show 10 ≤ 13 by decide))
  simpa only [Atlas.P,Pi.add_apply,Pi.smul_apply,neg_mul] using ((K_taylor w i j).exp (-2)).add h

theorem speed_taylor (w : Window u a) (b : Gauge u) (i j : I) :
    TaylorJet s a (fun d => b.speed d i j) := by
  have e := TaylorJet.of_small ((speed_error w b i j).mono (show 10 ≤ 12 by decide))
  have h : TaylorJet s a (fun d => freeDrift u d i j) := by
    simpa only [freeDrift,freeBend,bareTensor,Pi.smul_apply,neg_mul,one_mul] using
      ((((K_taylor w i j).exp (-2)).scale 2).exp (-1))
  exact (e.add (h.scale (-4/c))).congr (fun _ _ => sub_add_cancel _ _)

theorem momentum_taylor (w : Window u a) (b : Gauge u) (i j : I) :
    TaylorJet s a (fun d => b.momentum d i j) :=
  dyadic_momentum (z:=u.z) (P:=u.P) (N:=b.N) (X:=b.shift) c u.sym (q_taylor w)
    (w_taylor w) (P_taylor w)
    (TaylorJet.shift (lapse_small w b) (by decide))
    (fun k => TaylorJet.of_small (((gauge_small w b).2 k).mono (by decide))) i j

theorem force_taylor (w : Window u a) (b : Gauge u) (i j : I) :
    TaylorJet s a (fun d => b.canonicalMomentum d i j) := by
  apply (((momentum_taylor w b i j).exp 2).add ((K_taylor w i j).scale 2)).congr
  intro d hd
  rw [Gauge.canonicalMomentum,u.K_eq (w.inside _ hd)]
  rfl

#print axioms q_taylor
#print axioms P_taylor
#print axioms speed_taylor
#print axioms momentum_taylor
#print axioms force_taylor
end ADM.Quantum.Osgood
