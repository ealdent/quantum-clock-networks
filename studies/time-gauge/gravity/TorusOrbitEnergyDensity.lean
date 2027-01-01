import TorusOrbitEnergyInputs

/-! # Quadratic volume remainder for all smooth trace-free data in the atlas -/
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


theorem det_jets {A : ChartState → Tensor R}
    (hA : ∀ i j, JetBound s a n (fun d => A d i j)) :
    JetBound s a (n+(n+n)) (fun d => det (A d)) := by
  unfold det
  exact ((hA 0 0 |>.mul (((hA 1 1).mul (hA 2 2)).sub ((hA 1 2).mul (hA 2 1)))).sub
    ((hA 0 1).mul (((hA 1 0).mul (hA 2 2)).sub ((hA 1 2).mul (hA 2 0))))).add
    ((hA 0 2).mul (((hA 1 0).mul (hA 2 1)).sub ((hA 1 1).mul (hA 2 0))))

theorem free_det {A : Tensor R} (h : LatticeAtlas.Free A) :
    det (delta+A) - 1 =
      (A 0 0 * (A 1 1 + A 2 2) + (A 1 1*A 2 2 - A 1 2*A 2 1)
        - (A 0 1*A 1 0 + A 0 2*A 2 0)) + det A := by
  have t := h.trace
  simp [pair,delta,Fin.sum_univ_three] at t
  simp [det,delta]
  apply TorusSpace.eval_ext
  intro x
  have hx := congrArg (eval x) t
  simp only [map_mul,map_one,map_zero,map_sub,map_add] at hx ⊢
  linear_combination hx

theorem core_det_small (w : Window u a) :
    JetBound s a 14 (fun d => det (Quantum.g (u.core d)).q - 1) := by
  simp only [u.metric,free_det (u.freeX _)]
  have j := X_small w
  exact ((((j 0 0).mul ((j 1 1).add (j 2 2))).add
      (((j 1 1).mul (j 2 2)).sub ((j 1 2).mul (j 2 1)))).sub
    (((j 0 1).mul (j 1 0)).add ((j 0 2).mul (j 2 0)))).add
      ((det_jets (A:=u.X) j).mono (by decide))

theorem core_v_uniform (w : Window u a) :
    JetBound s a 0 (fun d => (Quantum.g (u.core d)).v) := by
  have hd := det_jets (A:=fun d => (Quantum.g (u.core d)).q) (core_q_uniform w)
  apply (hd.mul (core_w_uniform w)).congr
  intro d _
  rw [← g_square,mul_assoc,(Quantum.g _).volume,mul_one]

theorem density_square (z : Q) (x : Point) :
    eval x (((Quantum.g z).v - 1) * ((Quantum.g z).v - 1)) ≤
      eval x ((det (Quantum.g z).q - 1) * (det (Quantum.g z).q - 1)) := by
  have h : 0 < eval x (Quantum.g z).v := Torus.volume_positive _ (admissible z).2.2.2 x
  rw [← g_square]
  simp only [map_mul,map_sub,map_one]
  have ht := mul_le_mul_of_nonneg_left
    (show 1 ≤ (eval x (Quantum.g z).v+1)^2 by nlinarith)
    (sq_nonneg (eval x (Quantum.g z).v-1))
  linarith only [ht]

theorem core_v_small (w : Window u a) :
    JetBound s a 13 (fun d => (Quantum.g (u.core d)).v - 1) := by
  apply ((core_v_uniform w).sub (JetBound.const 1)).interpolate (n:=14) _
    (by decide) (by decide)
  exact ((core_det_small w).mul (core_det_small w)).mean.congr fun _ _ =>
    TorusSpace.KernelTrace.mean_mono (density_square _)

theorem core_w_small (w : Window u a) :
    JetBound s a 13 (fun d => (Quantum.g (u.core d)).w - 1) := by
  apply ((core_v_small w).mul (core_w_uniform w)).neg.congr
  intro d _
  rw [sub_mul,(Quantum.g _).volume,one_mul,neg_sub]

#print axioms free_det
#print axioms core_v_small
#print axioms core_w_small
end ADM.Quantum.Osgood
