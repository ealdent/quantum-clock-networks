import TorusOrbitEnergyRicci

/-! # Constraint residual on the free physical momentum -/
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


open LatticeLift (kin flux flux_left flux_flat)
open LatticeChart (scalarEq vectorEq)

def bareTensor (u : Atlas s c) (d : ChartState) := exp (-(2*d.1)) • u.K d

theorem bare_free (u : Atlas s c) (d : ChartState) :
    LatticeAtlas.Free (bareTensor u d) := (u.freeK d).scale _

theorem bare_small (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => bareTensor u d i j) := by
  simpa only [bareTensor,Pi.smul_apply,neg_mul] using (K_small w i j).exp (-2)

theorem bare_trace (w : Window u a) :
    JetBound s a 14 (fun d => pair (Quantum.g (u.core d)).q (bareTensor u d)) := by
  simp only [u.metric,add_pair,(bare_free u _).trace,zero_add]
  exact pair_jets (A:=u.X) (B:=bareTensor u) (X_small w) (bare_small w)

theorem bare_kinetic (w : Window u a) :
    JetBound s a 14 (fun d => kin (Quantum.g (u.core d)).q (bareTensor u d) (bareTensor u d)) := by
  have hm := both_jets (A:=fun d => (Quantum.g (u.core d)).q) (B:=bareTensor u)
    (core_q_uniform w) (bare_small w)
  have ht := pair_jets (A:=bareTensor u) (B:=fun d => both (Quantum.g (u.core d)).q
    (bareTensor u d)) (bare_small w) hm
  have hj := (bare_trace w).mono (show 7 ≤ 14 by decide)
  exact ht.sub ((JetBound.const (half R)).mul (hj.mul hj))

theorem bare_scalar (w : Window u a) :
    JetBound s a 14 (fun d => scalarEq (u.core d) ((2/c)*exp (-d.1)) (bareTensor u d)) := by
  have h := (((core_w_uniform w).mul (bare_kinetic w)).sub ((core_v_uniform w).mul
    (core_scalar w))).exp (-1)
  simpa only [scalarEq,neg_one_mul,mul_smul] using (bare_trace w).sub (h.scale (2/c))

theorem bare_vector (w : Window u a) (l : I) :
    JetBound s a 14 (fun d => vectorEq (u.core d) (bareTensor u d) l) := by
  simp only [vectorEq,u.metric,flux_left,flux_flat (bare_free u _).sym,
    (bare_free u _).div,Pi.zero_apply,add_zero,neg_zero,zero_add]
  apply JetBound.scale
  apply JetBound.center
  unfold flux
  refine JetBound.sum _ fun i _ => JetBound.sum _ fun j _ => ?_
  have h := bare_small w i j
  exact (h.mul ((X_small w i j).d l)).sub
    (((h.mul (X_small w l j)).d i).add ((h.mul (X_small w i l)).d j))

#print axioms bare_trace
#print axioms bare_scalar
#print axioms bare_vector
end ADM.Quantum.Osgood
