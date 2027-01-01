import TorusOrbitEnergyStaticFields

/-! # First-order residuals on the displaced metric -/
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

open LatticeLift (kin flux)
open LatticeChart (scalarEq vectorEq)
variable (M : Margin u a e)
include M

theorem offset_ricci (i j : I) :
    Fine s a 31 (fun d => ricci chart (Quantum.g (u.core (offset e d))).G i j) := by
  let G := fun d => (Quantum.g (u.core (offset e d))).G
  have ht (k : I) : Fine s a 31 (fun d => trace (G d) k) :=
    Fine.sum Finset.univ fun l _ => offset_G M l k l
  simp only [ricci,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dT,jac]
  refine Fine.sub (Fine.sum _ fun k _ => ?_) ((ht j).d i)
  exact (((offset_G M k i j).d k).add
    (((ht k).mul (offset_G M k i j)).mono (by decide))).sub
    (Fine.sum _ fun l _ => ((offset_G M k i l).mul (offset_G M l k j)).mono (by decide))

theorem offset_ric :
    Fine s a 31 (fun d => (Quantum.g (u.core (offset e d))).ric) :=
  fine_pair (A:=fun d => (Quantum.g (u.core (offset e d))).b)
    (B:=fun d => ricci chart (Quantum.g (u.core (offset e d))).G)
    (fun i j => ((core_b_uniform M.wide i j).offset M).fine0) (offset_ricci M)

theorem offset_scalar :
    Fine s a 31 (fun d => scalarEq (u.core (offset e d))
      ((2/c)*exp (-d.1)) (bareTensor u (offset e d))) := by
  let P := fun d => bareTensor u (offset e d)
  let Q := fun d => (Quantum.g (u.core (offset e d))).q
  have hq (i j : I) : Fine s a 0 (fun d => Q d i j) :=
    ((core_q_uniform M.wide i j).offset M).fine0
  have hp := fine_both (A:=Q) (B:=P) hq (offset_bare M)
  have ht := fine_pair (A:=P) (B:=fun d => both (Q d) (P d)) (offset_bare M) hp
  have hj := fine_pair (A:=Q) (B:=P) hq (offset_bare M)
  have hk : Fine s a 31 (fun d => kin (Q d) (P d) (P d)) :=
    (ht.sub ((Fine.const (half R)).mul (hj.mul hj))).mono (by decide)
  have hw := ((core_w_uniform M.wide).offset M).fine0
  have hv := ((core_v_uniform M.wide).offset M).fine0
  simpa only [scalarEq,neg_one_mul,mul_smul] using hj.sub
    ((((hw.mul hk).sub (hv.mul (offset_ric M))).exp (-1)).scale (2/c))

theorem offset_vector (l : I) :
    Fine s a 31 (fun d => vectorEq (u.core (offset e d)) (bareTensor u (offset e d)) l) := by
  apply Fine.scale
  apply Fine.center
  unfold flux
  refine Fine.sum _ fun i _ => Fine.sum _ fun j _ => ?_
  have h := offset_bare M i j
  have q (i j : I) := ((core_q_uniform M.wide i j).offset M).fine0
  exact (h.mul ((q i j).d l)).sub (((h.mul (q l j)).d i).add ((h.mul (q i l)).d j))

#print axioms offset_ric
#print axioms offset_scalar
#print axioms offset_vector
end ADM.Quantum.Osgood
