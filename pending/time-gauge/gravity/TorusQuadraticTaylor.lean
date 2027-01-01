import TorusQuadraticTaylorBands

/-! # Uniform nonlinear Taylor bound on the Einstein clipping window -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open LatticeAtlas (site coefficient)
open TensorForm (Index)
open TorusAtlas (Atlas Ball Coord weakCoord weaken wave shearUnit modeUnit X P)
open TorusAtlas.Clip (Window domain)
variable {s c a t : ℝ} {u : Atlas s c} {d : ChartState}
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000


private theorem hamilton_center (u : Atlas s c) (hr : Ball s u.t (t,0,0)) :
    u.H (t,0,0) = 0 := by
  obtain ⟨v⟩ := TorusModuli.chart_exists (∅ : Finset Site) t u.branch
  have hg := (u.cutoff_ray_germ hr v 0 0).self_of_nhds
  have he := hg.trans (v.factorization v.near.self_of_nhds _ _).self_of_nhds
  simpa [TorusAtlas.cutoff_apply] using he

private theorem factors (hd : Ball s u.t d) :
    ∃ M : Differential, vacuumRemainder u d = M.comp weaken := by
  have e : fderiv ℝ u.H d = (fderiv ℝ u.hw (weaken d)).comp weaken := by
    change fderiv ℝ (u.hw ∘ weaken) d = _
    rw [fderiv_comp d (u.analytic_hw hd.relaxed).differentiableAt weaken.differentiableAt,
      weaken.fderiv]
  refine ⟨(-4/c) • fderiv ℝ u.hw (weaken d) - (-Real.exp d.1/c) •
    (fderiv ℝ vacuumEnergy (weaken d) -
      (fderiv ℝ physicalMass (weakCoord d.2.1)).comp TorusAtlas.xIn),?_⟩
  rw [vacuumRemainder,clockJet,e]
  rfl

private def residual (u : Atlas s c) (d : ChartState) (t : ℝ) :=
  (-4/c) * u.H (ttRay t d) - (-Real.exp d.1/c) *
    (vacuumEnergy (weaken (ttRay t d)) - physicalMass (weakCoord (t • d.2.1)))

private theorem residual_deriv (w : Window u a) (hd : d ∈ domain s a)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (residual u d) (vacuumRemainder u (ttRay t d) (0,d.2)) t := by
  have hr : HasDerivAt (fun r => ttRay r d) (0,d.2) t :=
    TorusAtlas.LinearCenter.ray_deriv _ _ _ _
  have hh := (u.analytic_H (w.inside _ (ttRay_mem ht hd))).differentiableAt.hasFDerivAt
  have hv := (vacuumEnergy_smooth.contDiffAt
    (x:=weaken (ttRay t d))).differentiableAt (by norm_num)
  have hm := (physicalMass_smooth.contDiffAt
    (x:=weakCoord (t • d.2.1))).differentiableAt (by norm_num)
  have hx : HasDerivAt (fun r : ℝ => r • d.2.1) d.2.1 t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const d.2.1
  exact ((hh.comp_hasDerivAt t hr).const_mul (-4/c)).sub
    (((hv.hasFDerivAt.comp_hasDerivAt t (weaken.hasFDerivAt.comp_hasDerivAt t hr)).sub
      (hm.hasFDerivAt.comp_hasDerivAt t
        (weakCoord.hasFDerivAt.comp_hasDerivAt t hx))).const_mul (-Real.exp d.1/c))

private theorem residual_zero (w : Window u a) (hd : d ∈ domain s a) :
    residual u d 0 = 0 := by
  have h₀ := w.inside _ (ttRay_mem (t:=0) (by norm_num) hd)
  rw [ttRay_center] at h₀
  simp only [residual,ttRay_center,hamilton_center u h₀,vacuumEnergy_zero,zero_smul,
    map_zero,physicalMass_zero,mul_zero,sub_zero]

private theorem residual_one (u : Atlas s c) (d : ChartState) :
    residual u d 1 = (-4/c)*u.H d - (-Real.exp d.1/c)*quad 0 (weaken d) := by
  rw [residual,ttRay_one,one_smul,vacuumEnergy_eval]
  change _ = _ - _ * (stiffness (weakCoord d.2.1) + 0 * physicalMass (weakCoord d.2.1)
    + inertia d.1 * physicalMass (weakCoord d.2.2))
  ring

private theorem power (hd : d ∈ domain s a) :
    sizeTT d * sizeTT d ^ ((5:ℝ)/4) ≤
      timeBudget s a ^ ((9:ℝ)/8) * vacuumEnergy (weaken d) ^ ((9:ℝ)/8) := by
  have h := Real.rpow_le_rpow (sq_nonneg _) ((sizeTT_sq d).le.trans (comoving_bound hd))
    (show (0 : ℝ) ≤ 9/8 by norm_num)
  rw [Real.mul_rpow (timeBudget_pos _ _).le (vacuumEnergy_pos _),
    ← Real.rpow_natCast_mul (sizeTT_nonneg _),
    show (↑(2:ℕ):ℝ) * (9/8) = 1 + 5/4 by norm_num,
    Real.rpow_one_add' (sizeTT_nonneg _) (by norm_num)] at h
  exact h

/-- The oscillator captures the complete quadratic part of the true
Hamiltonian, uniformly on the entire infinite-dimensional window. -/
theorem taylor (w : Window u a) :
    ∃ C > (0:ℝ), ∀ d ∈ domain s a,
      |(-4/c)*u.H d - (-Real.exp d.1/c)*quad 0 (weaken d)| ≤
        C * vacuumEnergy (weaken d) ^ ((9:ℝ)/8) := by
  obtain ⟨B,hB,h⟩ := rapid_remainder w 2
  have hs : 0 ≤ ∑' i, summand i := tsum_nonneg fun i => (summand_pos i).le
  have hb := timeBudget_pos s a
  refine ⟨1 + B * (5 + ∑' i, summand i) * timeBudget s a ^ ((9:ℝ)/8),
    by positivity,fun d hd => ?_⟩
  obtain ⟨t,ht,hv⟩ := exists_hasDerivAt_eq_slope
    (residual u d) (fun r => vacuumRemainder u (ttRay r d) (0,d.2))
    zero_lt_one (fun r hr => (residual_deriv w hd hr).continuousAt.continuousWithinAt)
    (fun r hr => residual_deriv w hd (Ioo_subset_Icc_self hr))
  rw [residual_zero w hd,residual_one,sub_zero,sub_zero,div_one] at hv
  rw [← hv]
  have hm := ttRay_mem (Ioo_subset_Icc_self ht) hd
  have hvac := vacuumEnergy_pos d
  refine (radial_bound _ (factors (w.inside _ hm))
    (B:=B * sizeTT d ^ ((5:ℝ)/4)) (mul_nonneg hB
      (Real.rpow_nonneg (sizeTT_nonneg _) _)) (fun b => ?_) d).trans ?_
  · refine (h _ hm b).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sizeTT_nonneg _) ?_
        (by norm_num)) hB) (pow_nonneg (bandFreq_pos _).le _))
    rw [size_scale ht.1.le]
    exact mul_le_of_le_one_left (sizeTT_nonneg _) ht.2.le
  · have hr := mul_le_mul_of_nonneg_left (power hd)
      (show 0 ≤ B * (5 + ∑' i, summand i) by positivity)
    linarith only [hr,Real.rpow_nonneg hvac ((9:ℝ)/8)]

#print axioms taylor
end ADM.Quantum.Osgood.Quadratic
