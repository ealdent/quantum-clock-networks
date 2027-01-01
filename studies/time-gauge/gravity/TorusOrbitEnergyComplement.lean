import TorusOrbitEnergyBare

/-! # The elliptic complement is higher order on the whole atlas window -/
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


open LatticeChart (scalarEq vectorEq)
open TorusMetric (normal bend drift)

theorem Z_small (w : Window u a) (i j : I) :
    JetBound s a 13 (fun d => u.Z d i j) := by
  let V := fun d : ChartState => vectorEq (u.core d) (bareTensor u d)
  have hl := (bare_scalar w).mul (bare_scalar w)
  have hv := dot_jets (A:=V) (B:=V) (bare_vector w) (bare_vector w)
  have h := (hl.add hv).scale 100
  apply (Z_uniform w i j).interpolate (n:=14) _ (by decide) (by decide)
  apply h.mean.congr
  intro d hd
  rw [map_smul,map_add,smul_eq_mul]
  exact TorusInterpolation.chart_component (w.inside _ hd) i j

theorem P_small (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => u.P d i j) :=
  (bare_small w i j).add ((Z_small w i j).mono (by decide))

theorem P_trace (w : Window u a) :
    JetBound s a 13 (fun d => pair (Quantum.g (u.core d)).q (u.P d)) := by
  simp only [Atlas.P,pair_add]
  exact ((bare_trace w).mono (by decide)).add
    (pair_jets (A:=fun d => (Quantum.g (u.core d)).q) (B:=u.Z) (core_q_uniform w) (Z_small w))

theorem both_offset (A P : Tensor R) :
    both (delta+A) P - P = act A (act P (transpose (delta+A))) + act P (transpose A) := by
  have e : transpose ((delta : Tensor R)+A) = delta + transpose A := by
    funext i j
    simp only [transpose,Pi.add_apply,delta_sym j i]
  rw [both_act,add_act,delta_act,e,act_add,act_delta]
  abel

theorem bend_lower (w : Window u a) (i j : I) :
    JetBound s a 14 (fun d => both (Quantum.g (u.core d)).q (u.P d) i j - u.P d i j) := by
  have hu := act_jets (A:=u.P) (B:=fun d => transpose (Quantum.g (u.core d)).q)
    (P_small w) (fun i j => core_q_uniform w j i)
  have h := act_jets (A:=u.X) (B:=fun d => act (u.P d) (transpose (Quantum.g (u.core d)).q))
    (X_small w) hu i j
  have k := act_jets (A:=u.P) (B:=fun d => transpose (u.X d))
    (P_small w) (fun i j => X_small w j i) i j
  apply (h.add k).congr
  intro d _
  rw [u.metric]
  exact congrFun (congrFun (both_offset (u.X d) (u.P d)).symm i) j

#print axioms Z_small
#print axioms P_trace
#print axioms bend_lower
end ADM.Quantum.Osgood
