import ConeFields
import ConeDeriv

/-! # Cauchy data along the characteristic diagonal -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set
open scoped Interval ContDiff ENat
set_option maxHeartbeats 700000

/-- The free wave in characteristic coordinates. The time derivative on
the diagonal is v times the difference of the two partial derivatives. -/
def data (v : ℝ) (g h : ℝ → ℂ) : Field := fun p =>
  (g p.1 + g p.2) / 2 + (1 / (2 * (v : ℂ))) * (∫ r in p.2..p.1, h r)

variable {g h : ℝ → ℂ}

theorem data_diag (v : ℝ) (g h : ℝ → ℂ) (x : ℝ) : data v g h (x,x) = g x := by
  simp only [data, intervalIntegral.integral_same, mul_zero, add_zero]
  ring

theorem data_zero_on (v : ℝ) {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, g t = 0) (hh : ∀ t ∈ Icc a b, h t = 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    data v g h (x,y) = 0 := by
  have e : (∫ r in y..x, h r) = ∫ _ in y..x, (0 : ℂ) :=
    intervalIntegral.integral_congr (fun r hr => hh r (uIcc_subset_Icc hy hx hr))
  simp [data, hg x hx, hg y hy, e]

private theorem integral_c2 (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (fun x => ∫ t in (0:ℝ)..x, h t) := by
  have he (x : ℝ) := (hh.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (he x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x => ∫ t in (0:ℝ)..x, h t) = h from funext fun x => (he x).deriv]
  exact hh

theorem data_c2 (v : ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (data v g h) := by
  have hc := integral_c2 hh
  have e (x y : ℝ) : (∫ r in y..x, h r) =
      (∫ r in (0:ℝ)..x, h r) - (∫ r in (0:ℝ)..y, h r) :=
    (sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hh.continuous.intervalIntegrable 0 y) (hh.continuous.intervalIntegrable y x)).symm).symm
  rw [show data v g h = fun p : ℝ × ℝ => (g p.1 + g p.2) / 2 +
    (1 / (2 * (v : ℂ))) * ((∫ r in (0:ℝ)..p.1, h r) - (∫ r in (0:ℝ)..p.2, h r)) from by
      funext p
      rw [data, e p.1 p.2] ]
  exact (((hg.comp contDiff_fst).add (hg.comp contDiff_snd)).div_const 2).add
    (contDiff_const.mul ((hc.comp contDiff_fst).sub (hc.comp contDiff_snd)))

theorem data_dt (v : ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (p : ℝ × ℝ) :
    dt (data v g h) p = deriv g p.1 / 2 + (1 / (2 * (v : ℂ))) * h p.1 := by
  have dg := (hg.differentiable (by norm_num) p.1).hasDerivAt
  have dh := (hh.continuous.integral_hasStrictDerivAt p.2 p.1).hasDerivAt
  have e := ((dg.add (hasDerivAt_const p.1 (g p.2))).div_const 2).add
    (dh.const_mul (1 / (2 * (v : ℂ))))
  simpa only [dt, data, add_zero] using e.deriv

theorem data_dx (v : ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (p : ℝ × ℝ) :
    dx (data v g h) p = deriv g p.2 / 2 - (1 / (2 * (v : ℂ))) * h p.2 := by
  have dg := (hg.differentiable (by norm_num) p.2).hasDerivAt
  have dh : HasDerivAt (fun t => ∫ r in t..p.1, h r) (-h p.2) p.2 :=
    intervalIntegral.integral_hasDerivAt_left (hh.continuous.intervalIntegrable p.2 p.1)
      hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuous.continuousAt
  have e := (((hasDerivAt_const p.2 (g p.1)).add dg).div_const 2).add
    (dh.const_mul (1 / (2 * (v : ℂ))))
  simpa only [dx, data, zero_add, mul_neg, sub_eq_add_neg] using e.deriv

theorem data_velocity {v : ℝ} (hv : v ≠ 0) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (x : ℝ) :
    (v:ℂ) * (dt (data v g h) (x,x) - dx (data v g h) (x,x)) = h x := by
  rw [data_dt v hg hh, data_dx v hg hh]
  have hn : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  dsimp only
  field_simp
  ring

#print axioms data_diag
#print axioms data_zero_on
#print axioms data_c2
#print axioms data_dt
#print axioms data_dx
#print axioms data_velocity
end ADM.Cone.KG
