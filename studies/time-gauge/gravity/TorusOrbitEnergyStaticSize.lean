import TorusOrbitEnergyStaticTail

/-! # Deriving the logarithmic estimate on the momentum and physical L² size -/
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
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}
variable {E W : ℝ}

def kineticPrice (a L : ℝ) := 2 * (1 + L * (1 + L + (L+tailTotal a)))

def staticPrice (a L : ℝ) := 1 + L + L * kineticPrice a L

theorem kineticPrice_nn (a : ℝ) (hL : 0 ≤ L) : 0 ≤ kineticPrice a L := by
  have := tailTotal_nn a
  unfold kineticPrice
  positivity

theorem staticPrice_nn (a : ℝ) (hL : 0 ≤ L) : 0 ≤ staticPrice a L := by
  have := kineticPrice_nn a hL
  unfold staticPrice
  positivity

theorem square_log (he : 0 ≤ E) (D : ℝ) : E ≤ E * lossLog D E ^2 :=
  le_mul_of_one_le_right he (one_le_pow₀ (lossLog_one D E))

theorem static_kinetic (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hD : 1 ≤ D) :
    staticHessian u e d.1 0 d.2.2 ≤
      kineticPrice a L * Estatic u e d * lossLog D (Estatic u e d)^2 := by
  have hr := (domain_iff.mp hd).1
  have hs := square_log (E_pos M h hd) D
  have hl := h.pos
  have hx := (static_position_mass M h hd).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have hy := (h.position _ hr _).trans (mul_le_mul_of_nonneg_left
    (add_le_add hx (static_curve M h hd hD)) hl.le)
  refine (static_parallelogram M h hr (perturb e d).2.1 d.2.2).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add ((E_decomp M h hd).1.trans hs) hy)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold kineticPrice
  ring

theorem static_size (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hD : 1 ≤ D) :
    sizeTT (perturb e d) ≤ Real.sqrt (staticPrice a L) * Real.sqrt (Estatic u e d) *
      lossLog D (Estatic u e d) := by
  have hl := h.pos
  have hw := lossLog_pos D (Estatic u e d)
  have hs := square_log (E_pos M h hd) D
  have hx := (static_position_mass M h hd).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have hq := (h.kinetic _ (domain_iff.mp hd).1 d.2.2).trans
    (mul_le_mul_of_nonneg_left (static_kinetic M h hd hD) hl.le)
  refine (sq_le_sq₀ (sizeTT_nonneg _) (by positivity)).mp ?_
  rw [sizeTT_sq,mul_pow,mul_pow,Real.sq_sqrt (staticPrice_nn _ hl.le),Real.sq_sqrt (E_pos M h hd)]
  refine (add_le_add hx hq).trans_eq ?_
  unfold staticPrice
  ring

theorem static_cross (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hD : 1 ≤ D) (hu : Estatic u e d ≤ D / exp 1) :
    |staticA u e d (0,0,d.2.2)| ≤ Real.sqrt (kineticPrice a L) * phi D (Estatic u e d) := by
  have hw := lossLog_pos D (Estatic u e d)
  have he := E_pos M h hd
  rw [← log_cost he hu]
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs,mul_pow,Real.sq_sqrt (kineticPrice_nn _ h.pos.le)]
  have hr := (domain_iff.mp hd).1
  have hv := static_cs M h hr (perturb e d).2.1 d.2.2 0 d.2.2
  exact (hv.trans (mul_le_mul (E_decomp M h hd).1 (static_kinetic M h hd hD)
    (h.nonneg hr _ _) he)).trans_eq (by ring)

#print axioms static_kinetic
#print axioms static_size
#print axioms static_cross
end ADM.Quantum.Osgood
