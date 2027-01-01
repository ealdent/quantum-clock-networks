import TorusOrbitEnergyStaticRegular

/-! # Static mass and gradient control -/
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

theorem slope_sum (x : Coord) : Summable (fun i => (K i * coefficient x.2 i)^2) := by
  let g := (ContinuousLinearMap.apply ℝ ℝ (weakCoord x)).comp
    (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) (weakCoord x))
  simp only [← gradientMode_eval,sq]
  exact ((mass_sum gradientMode_norm).hasSum.map g g.continuous).summable

theorem modalMass_le (x : Coord) :
    modalMass x ≤ modalMass (thin x) + modalSlope x := by
  rw [modalMass,modalMass,physicalMass_apply,physicalMass_apply,modalSlope,stiffness_value,add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (le_add_of_nonneg_left (tsum_nonneg fun _ => sq_nonneg _)))
  apply (comoving_sum x).tsum_le_tsum _ (slope_sum x)
  intro i
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (K_ge_one i))

theorem static_position_mass (M : Margin u a e) (h : StaticBounds u a e L) (hd : d ∈ domain s a) :
    modalMass (perturb e d).2.1 ≤ (1+L) * Estatic u e d := by
  rw [add_mul,one_mul]
  exact (modalMass_le _).trans (add_le_add (E_decomp M h hd).2.1 (static_slope M h hd))

theorem static_parameter (hd : d ∈ domain s a) (e : Hom) (i : Index) :
    |coefficient (perturb e d).2.1.2 i| ≤ exp (-(K i))*a := by
  have h : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : envelope i ≤ exp (-(K i)) := Real.exp_le_exp.mpr (by linarith)
  have hx : |d.2.1.2 i| ≤ a := (d.2.1.2.norm_coe_le_norm i).trans (domain_iff.mp hd).2.1.2
  have hh : (perturb e d).2.1.2 = d.2.1.2 := sub_zero _
  rw [coefficient,hh,abs_mul,abs_of_pos (envelope_pos _)]
  exact mul_le_mul he hx (abs_nonneg _) (Real.exp_pos _).le

def lossLog (D E : ℝ) := max 1 (log (D/E))

theorem lossLog_one (D E : ℝ) : 1 ≤ lossLog D E := le_max_left _ _

theorem lossLog_pos (D E : ℝ) : 0 < lossLog D E := zero_lt_one.trans_le (lossLog_one _ _)

theorem log_cost (he : 0 ≤ E) (hu : E ≤ D / exp 1) :
    E * lossLog D E = phi D E := by
  rw [lossLog,mul_max_of_nonneg _ _ he,mul_one]
  exact max_eq_right (cost_phi he hu)

theorem log_high (hd : 1 ≤ D) (he : 0 < E) {k : ℝ} (hh : lossLog D E ≤ k) :
    exp (-k) ≤ E := by
  have hp : 0 < D := zero_lt_one.trans_le hd
  have hh' := Real.exp_le_exp.mpr ((le_max_right 1 (log (D/E))).trans hh)
  rw [Real.exp_log (div_pos hp he)] at hh'
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  exact hd.trans ((div_le_iff₀' he).mp hh')

#print axioms slope_sum
#print axioms modalMass_le
#print axioms static_position_mass
#print axioms static_parameter
#print axioms log_cost
#print axioms log_high
end ADM.Quantum.Osgood
