import TorusOrbitEnergyInverse

/-! # The two first-order Christoffel traces vanish for transverse traceless data -/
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


theorem kind_trace {A : Tensor R} (h : LatticeAtlas.Free A) (k : I) :
    ∑ i, firstKind chart A i k i = 0 := by
  have he : ∑ i, A i i = 0 := by simpa only [pair_delta,diag] using h.trace
  have hsym (i : I) : A k i = A i k := h.sym k i
  simp only [firstKind,hsym,add_sub_cancel_right,← Finset.mul_sum,← map_sum,he,
    map_zero,mul_zero]

theorem kind_diag {A : Tensor R} (h : LatticeAtlas.Free A) (k : I) :
    ∑ i, firstKind chart A k i i = 0 := by
  have he : ∑ i, A i i = 0 := by simpa only [pair_delta,diag] using h.trace
  have hd : ∑ i, chart.d i (A i k) = 0 := congrFun h.div k
  have hsym (i : I) : A k i = A i k := h.sym k i
  simp only [firstKind,hsym,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← map_sum,he,hd,map_zero,add_zero,sub_zero,mul_zero]

theorem core_trace (w : Window u a) (k : I) :
    JetBound s a 14 (fun d => trace (Quantum.g (u.core d)).G k) := by
  have h := JetBound.sum (A:=fun d i => (Quantum.g (u.core d)).G i k i -
    firstKind chart (u.X d) i k i) Finset.univ fun i _ => core_G_error w i k i
  simpa only [trace,diag,slice,Finset.sum_sub_distrib,kind_trace (u.freeX _),sub_zero] using h

theorem core_diag (w : Window u a) (k : I) :
    JetBound s a 14 (fun d => diag ((Quantum.g (u.core d)).G k)) := by
  have h := JetBound.sum (A:=fun d i => (Quantum.g (u.core d)).G k i i -
    firstKind chart (u.X d) k i i) Finset.univ fun i _ => core_G_error w k i i
  simpa only [diag,Finset.sum_sub_distrib,kind_diag (u.freeX _),sub_zero] using h

def ricciDrift (G : Connection R) (i j : I) := ∑ k, chart.d k (G k i j)

theorem ricci_residual (w : Window u a) (i j : I) :
    JetBound s a 14 (fun d => ricci chart (Quantum.g (u.core d)).G i j -
      ricciDrift (Quantum.g (u.core d)).G i j) := by
  have h := fun k => (((core_trace w k).mono (show 7 ≤ 14 by decide)).mul (core_G w k i j)).sub
      (act_jets (A:=fun d => (Quantum.g (u.core d)).G k)
        (B:=fun d => ADM.slice (Quantum.g (u.core d)).G k) (core_G w k)
        (fun l n => core_G w l k n) i j)
  have H := JetBound.sum (A:=fun d k => trace (Quantum.g (u.core d)).G k *
    (Quantum.g (u.core d)).G k i j -
      act ((Quantum.g (u.core d)).G k) (ADM.slice (Quantum.g (u.core d)).G k) i j)
    Finset.univ (fun k _ => h k)
  apply (H.sub ((core_trace w j).d i)).congr
  intro d _
  simp only [ricci,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,dT,ricciDrift,jac]
  abel

#print axioms kind_trace
#print axioms kind_diag
#print axioms core_trace
#print axioms core_diag
#print axioms ricci_residual
end ADM.Quantum.Osgood
