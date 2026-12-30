import ModularTime.SmallSteps

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix
open scoped Matrix.Norms.Operator

theorem by_row {f : ℝ → Pair} {v : Pair} (h : ∀ i j,
    HasDerivAt (fun t => f t i j) (v i j) 0) : HasDerivAt f v 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (h i j).tendsto_slope_zero

theorem ds : HasDerivAt (fun t => (parameter t)⁻¹) (-Complex.I) 0 := by
  have e : HasDerivAt parameter Complex.I 0 := by
    unfold parameter
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const
      Complex.I).const_add (1:ℂ))
  convert (hasDerivAt_inv (nonzero (0:ℝ))).comp 0 e using 1
  norm_num [parameter]

theorem start : transfer 0 = 1 := by
  have h := (compressed 0).2
  rwa [connection,sub_self] at h

theorem transfer_slope : HasDerivAt transfer ((-Complex.I) • op) 0 := by
  have c := hasDerivAt_const (0:ℝ) (2:ℂ)
  have b := ds.pow 2
  have d := ds.pow 3
  have p := (((c.add (ds.const_mul 2)).sub (b.const_mul 2)).add d).div_const 3
  have q := b.sub d
  apply by_row
  intro i j
  fin_cases i <;> fin_cases j
  · convert p using 1
    norm_num [op,parameter]
    all_goals ring
  · convert q.div_const 3 using 1
    norm_num [op,parameter]
    all_goals ring
  · convert q using 1
    norm_num [op,parameter]
    all_goals ring
  · convert d using 1
    norm_num [op,parameter]
    all_goals ring

end ModularTime.RayModel
end
