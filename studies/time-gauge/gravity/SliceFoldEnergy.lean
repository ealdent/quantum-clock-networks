import SliceFold
import SliceHardyEnergyApprox

/-! # The full self-adjoint generator in the Fourier representation -/
noncomputable section
namespace ADM.Slice.Fold
open Filter MeasureTheory Shift GroupLaw
open Gowdy.Weyl (fourier phase phase_zero)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {x w : H}

/-- Extract the multiplier from strong differentiability. A single countable
subsequence supplies all the almost-everywhere difference quotients. -/
theorem fourier_velocity (hd : HasDerivAt (fun t => flow t x) w 0) :
    ∀ᵐ r : ℝ ∂volume, fourier w r = -Complex.I * |r| * fourier x r := by
  have he : HasDerivAt (fun t => fourier (flow t x)) (fourier w) 0 :=
    (fourier.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at he
  simp only [zero_add,group.zero,ContinuousLinearMap.one_apply] at he
  obtain ⟨t,ht,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae'
  have hquot (s : ℝ) :
      ∀ᵐ r : ℝ ∂volume, (s⁻¹ • (fourier (flow s x) - fourier x)) r =
        s⁻¹ • (phase (-s * |r|) * fourier x r - fourier x r) := by
    filter_upwards [Lp.coeFn_smul s⁻¹ (fourier (flow s x) - fourier x),
      Lp.coeFn_sub (fourier (flow s x)) (fourier x),fourier_flow s x] with r hr hs hx
    rw [hr,Pi.smul_apply,hs,Pi.sub_apply,hx]
  filter_upwards [hlim,ae_all_iff.mpr fun n => hquot (t n)] with r hr hn
  have hp := hasDerivAt_iff_tendsto_slope_zero.mp (Hardy.phase_rate |r| (fourier x r))
  simp only [zero_add,neg_zero,zero_mul,phase_zero,one_mul] at hp
  exact tendsto_nhds_unique hr ((hp.comp ht).congr' (Eventually.of_forall fun n => (hn n).symm))

theorem fourier_energy (v : ↥(domain flow)) :
    ∀ᵐ r : ℝ ∂volume, fourier (energy flow v) r = (Complex.ofReal |r|) * fourier v.val r := by
  have hd : HasDerivAt (fun t => flow t v.val) (GroupLaw.velocity flow v) 0 := domain_deriv v
  rw [energy_eq,map_smul]
  filter_upwards [Lp.coeFn_smul Complex.I (fourier (GroupLaw.velocity flow v)),
    fourier_velocity hd] with r hr hv
  rw [hr,Pi.smul_apply,smul_eq_mul,hv,← mul_assoc,← mul_assoc,mul_neg,
    Complex.I_mul_I,neg_neg,one_mul]

/-- The exact graph, including sufficiency of the multiplier condition.
Maximality avoids any assumptions about smooth representatives. -/
theorem generator_iff (x y : H) :
    (∃ v : ↥(domain flow), v.val = x ∧ energy flow v = y) ↔
      ∀ᵐ r : ℝ ∂volume, fourier y r = (Complex.ofReal |r|) * fourier x r := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact fourier_energy v
  intro h
  apply group.generator.maximal
  intro v
  change ⟪energy flow v,x⟫_ℂ = ⟪v.val,y⟫_ℂ
  rw [← fourier.inner_map_map,← fourier.inner_map_map v.val y,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_energy v,h] with r hr hy
  rw [hr,hy,← smul_eq_mul (Complex.ofReal |r|) (fourier v.val r),
    ← smul_eq_mul (Complex.ofReal |r|) (fourier x r),inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem domain_iff (x : H) :
    x ∈ domain flow ↔ MemLp (fun r : ℝ => Complex.ofReal |r| * fourier x r) 2 volume := by
  constructor
  · intro hx
    let v : ↥(domain flow) := ⟨x,hx⟩
    exact MemLp.ae_eq (fourier_energy v) (Lp.memLp (fourier (energy flow v)))
  intro hi
  let y := fourier.symm (hi.toLp _)
  have he := (generator_iff x y).mpr (by
    unfold y
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hi.coeFn_toLp)
  obtain ⟨v,rfl,_⟩ := he
  exact v.property

theorem energy_formula (v : ↥(domain flow)) :
    Integrable (fun r : ℝ => |r| * ‖fourier v.val r‖^2) volume ∧
    (⟪v.val,energy flow v⟫_ℂ).re = ∫ r : ℝ, |r| * ‖fourier v.val r‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (fourier v.val) (fourier (energy flow v))
  have he : (fun r : ℝ => (⟪fourier v.val r, fourier (energy flow v) r⟫_ℂ).re) =ᵐ[volume]
      fun r : ℝ => |r| * ‖fourier v.val r‖^2 := by
    filter_upwards [fourier_energy v] with r hr
    rw [hr,← smul_eq_mul (Complex.ofReal |r|) (fourier v.val r),inner_smul_right,Complex.re_ofReal_mul]
    exact congrArg (|r| * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (fourier v.val r))
  refine ⟨hi.re.congr he, ?_⟩
  rw [← fourier.inner_map_map,L2.inner_def]
  exact (integral_re hi).symm.trans (integral_congr_ae he)

theorem energy_pos (v : ↥(domain flow)) (hv : v.val ≠ 0) :
    0 < (⟪v.val,energy flow v⟫_ℂ).re := by
  rw [(energy_formula v).2]
  have hn : ∀ r : ℝ, 0 ≤ |r| * ‖fourier v.val r‖^2 := fun _ => by positivity
  refine (integral_nonneg hn).lt_of_ne fun hz => hv ?_
  have he := (integral_eq_zero_iff_of_nonneg hn (energy_formula v).1).mp hz.symm
  have h₀ : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by rw [ae_iff]; simp
  apply fourier.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [he,h₀,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hne hzero
  rw [hzero]
  change |r| * ‖fourier v.val r‖^2 = 0 at hr
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left
    (abs_ne_zero.mpr hne)))

theorem floor : Lower flow 0 := by
  intro v
  rw [zero_mul,(energy_formula v).2]
  exact integral_nonneg fun _ => by positivity

theorem miss : ¬ Attains flow 0 (-1) :=
  fun h => (by norm_num : ¬ (0:ℝ) ≤ -1) (group.lower_iff.mp floor _ h)

#print axioms fourier_velocity
#print axioms fourier_energy
#print axioms generator_iff
#print axioms domain_iff
#print axioms energy_formula
#print axioms energy_pos
#print axioms floor
#print axioms miss
end ADM.Slice.Fold
