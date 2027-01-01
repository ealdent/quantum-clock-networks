import TorusOrbitEnergyMean

/-! # Uniform spatial derivative bounds on the exact clipped atlas -/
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


open TorusAtlas (State param)
open TorusAtlas.Local (JointAt)

theorem JetBound.weak (w : Window u a) (hf : ∀ d, Ball s u.t d → JointAt d f) :
    JetBound s a 0 (fun d => f (weaken d)) := by
  have h := analytic_locally_bounded w (A:=fun d _ _ => f d) (fun hd _ _ => hf _ hd)
  intro js
  obtain ⟨B,hB,hj⟩ := h 0 0 js
  obtain ⟨_,hs⟩ := hj.exists
  exact ⟨B,hB,fun d hd x => by rw [pow_zero,mul_one]; exact (hs d hd x).2⟩

theorem core_q_uniform (w : Window u a) (i j : I) :
    JetBound s a 0 (fun d => (Quantum.g (u.core d)).q i j) :=
  JetBound.weak (f:=fun y => (Quantum.g (u.cw y)).q i j) w fun _ hd x =>
    (u.analytic_record (u.bounds.q i j) hd x).analyticAt

theorem core_w_uniform (w : Window u a) :
    JetBound s a 0 (fun d => (Quantum.g (u.core d)).w) :=
  JetBound.weak (f:=fun y => (Quantum.g (u.cw y)).w) w fun _ hd x =>
    (u.analytic_record u.bounds.inv hd x).analyticAt

theorem Z_uniform (w : Window u a) (i j : I) : JetBound s a 0 (fun d => u.Z d i j) :=
  JetBound.weak (f:=fun y => u.zw y i j) w fun _ hd x => u.analytic_zw hd x i j

theorem X_uniform (w : Window u a) (i j : I) : JetBound s a 0 (fun d => u.X d i j) := by
  apply ((core_q_uniform w i j).sub (JetBound.const (delta i j))).congr
  intro d _
  rw [u.metric,Pi.add_apply,Pi.add_apply,add_sub_cancel_left]

theorem K_uniform (w : Window u a) (i j : I) : JetBound s a 0 (fun d => u.K d i j) :=
  JetBound.weak (f:=fun y => u.kw y i j) w fun _ hd => u.kw_analytic hd i j

theorem lapse_uniform (w : Window u a) (b : Gauge u) :
    JetBound s a 0 (fun d => b.N d) :=
  JetBound.weak (f:=fun y => TorusLapse.lapse c (b.f (param s u.t y))) w fun _ hd =>
    b.N_joint hd

theorem shift_uniform (w : Window u a) (b : Gauge u) (j : I) :
    JetBound s a 0 (fun d => b.shift d j) :=
  JetBound.weak (f:=fun y => b.V (param s u.t y) j) w fun _ hd x =>
    (u.analytic_record (b.cost.shift j) hd x).analyticAt

#print axioms core_q_uniform
#print axioms core_w_uniform
#print axioms Z_uniform
#print axioms X_uniform
#print axioms K_uniform
#print axioms lapse_uniform
#print axioms shift_uniform
end ADM.Quantum.Osgood
