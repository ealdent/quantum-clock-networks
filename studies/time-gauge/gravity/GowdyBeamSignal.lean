import GowdyBeamLocal

/-! # Exactly physical Weyl readouts -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def flying (n : ℕ) (r : ℝ) (t : Time) := Physical.evolve Fock.origin t (prepared n r)
def orbit (n : ℕ) (r : ℝ) (t : Time) (θ : ℝ) :=
  fromOne t (shift θ (input n r))

theorem flying_unit (n : ℕ) (r : ℝ) (t : Time) : ‖flying n r t‖ = 1 :=
  ((Physical.evolve _ _).norm_map _).trans (prepared_unit n r)

theorem orbit_cont (n : ℕ) (r : ℝ) (t : Time) : Continuous (orbit n r t) :=
  (fromOne t).continuous.comp (shift_continuous _)

theorem orbit_integral (n : ℕ) (r : ℝ) (t : Time) :
    (∫ θ in (0:ℝ)..circumference, orbit n r t θ) =
      (weight n r : ℂ) • (flying n r t).val := by
  let U := (fromOne t).toContinuousLinearEquiv.toContinuousLinearMap
  change (∫ θ in (0:ℝ)..circumference, U (shift θ (input n r))) =
    (weight n r : ℂ) • U (prepared n r).val
  rw [U.intervalIntegral_comp_comm ((shift_continuous _).intervalIntegrable _ _),←map_smul]
  apply congrArg U
  change (projection n r).val = ((weight n r : ℂ) • prepared n r).val
  rw [prepared_eq]

theorem orbit_inner (n : ℕ) (r : ℝ) (t : Time) (θ : ℝ) :
    ⟪(flying n r t).val,orbit n r t θ⟫_ℂ = (weight n r : ℂ)/(circumference : ℂ) := by
  change ⟪fromOne t (prepared n r).val,fromOne t (shift θ (input n r))⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_map,← (prepared n r).property θ,
    LinearIsometryEquiv.inner_map_map]
  have h : ⟪prepared n r,projection n r⟫_ℂ =
      (circumference:ℂ) * ⟪(prepared n r).val,input n r⟫_ℂ :=
    inner_projected (prepared n r) (input n r)
  rw [← prepared_eq,inner_smul_right,inner_self_eq_norm_sq_to_K,prepared_unit] at h
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr circumference_pos.ne'),mul_comm,←h]
  norm_num

def signal (B : Op Sector) (x : fixed) := ⟪x.val,B x.val⟫_ℂ
def mean (f : ℝ → ℂ) := (∫ θ in (0:ℝ)..circumference, f θ) / (circumference : ℂ)
def averageR (f : ℝ → ℝ) := (∫ θ in (0:ℝ)..circumference, f θ) / circumference

theorem signal_estimate {n : ℕ} {r : ℝ} {t : Time} (B : Op Sector)
    (χ : ℝ → ℂ) (hc : Continuous χ) {b : ℝ}
    (he : ∀ θ, ‖B (orbit n r t θ) - χ θ • orbit n r t θ‖ ≤ b) :
    weight n r * ‖signal B (flying n r t) - mean χ‖ ≤ b*circumference := by
  let x := (flying n r t).val
  let L := (innerSL ℂ x).comp B.toContinuousLinearEquiv.toContinuousLinearMap
  let d := (weight n r : ℂ)/(circumference : ℂ)
  have h : (∫ θ in (0:ℝ)..circumference, L (orbit n r t θ) - χ θ * d) =
      (weight n r:ℂ) * (signal B (flying n r t) - mean χ) := by
    rw [intervalIntegral.integral_sub (f:=fun θ => L (orbit n r t θ)) (g:=fun θ => χ θ * d)
      ((L.continuous.comp (orbit_cont n r t)).intervalIntegrable _ _)
      ((hc.mul continuous_const).intervalIntegrable _ _),
      L.intervalIntegral_comp_comm ((orbit_cont n r t).intervalIntegrable _ _),
      orbit_integral,map_smul,smul_eq_mul,intervalIntegral.integral_mul_const]
    change (weight n r : ℂ) * signal B (flying n r t) - _ = _
    unfold mean d
    ring
  have hu : ‖x‖ = 1 := flying_unit n r t
  have hf : ∀ θ, ‖L (orbit n r t θ) - χ θ * d‖ ≤ b := by
    intro θ
    change ‖⟪x,B (orbit n r t θ)⟫_ℂ - χ θ * d‖ ≤ b
    rw [show d = ⟪x,orbit n r t θ⟫_ℂ from (orbit_inner n r t θ).symm,
      ←inner_smul_right,←inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by rw [hu,one_mul]; exact he θ)
  have hw : 0 ≤ weight n r := norm_nonneg _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=circumference) (f:=fun θ => L (orbit n r t θ) - χ θ * d) (fun θ _ => hf θ)
  rwa [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,sub_zero,
    abs_of_pos circumference_pos] at hh

theorem real_mean (χ : ℝ → ℝ) (hc : Continuous χ) :
    (mean (fun θ => phase (χ θ))).re = averageR (fun θ => Real.cos (χ θ)) := by
  have hc' : Continuous (fun θ => phase (χ θ)) := by unfold phase; fun_prop
  unfold mean averageR
  rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,div_eq_mul_inv]
  congr 1
  change Complex.reCLM (∫ θ in (0:ℝ)..circumference, phase (χ θ)) = _
  rw [←Complex.reCLM.intervalIntegral_comp_comm (hc'.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  simp [phase,Complex.exp_re]

#print axioms orbit_inner
#print axioms signal_estimate
#print axioms real_mean

end ADM.Gowdy.Beam
