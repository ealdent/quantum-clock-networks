import ADMVolume
import ADMTransportMap
import ADMSylvester
import MetricOrdering

/-!
# Smeared volume and the spatial generators

The fixed shifts suffice for a symmetry obstruction. Separately the
field-dependent shift in the normal bracket gives a strictly signed
response in the same space of functions, before passing to any quotient.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler FieldTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

theorem tangent_volume (z : Q) (X : I → R) (f : R) :
    region.calculus.value z ((tangent X).S (smearedVolume f)) =
      -region.calculus.value z (smearedVolume (chart.dir X f)) := by
  rw [(tangent X).value, tangent_X]
  exact volume_flow z f X

theorem deform_volume (N M f : R) (z : Q) :
    region.calculus.value z ((deform N M).S (smearedVolume f)) =
      -region.calculus.value z (smearedVolume (chart.dir ((g z).metricShift N M) f)) := by
  rw [(deform N M).value, deform_X]
  exact volume_flow z f _

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {j : Domain.Wave region.calculus.value →ₗ[ℂ] K}

theorem spatial_volume_null (h : ∀ X, formSymmetric j (Calculus.D (tangent X))) (f : R) :
    j (region.realWave (.atom (smearedVolume f))) = 0 :=
  Positivity.spatial_null tangent smearedVolume volume_add tangent_volume h f

theorem spatial_no_faithful (h : ∀ X, formSymmetric j (Calculus.D (tangent X))) :
    ¬ Function.Injective j :=
  Positivity.spatial_no_faithful tangent smearedVolume volume_add tangent_volume h
    (q := flat 0) (by rw [smeared_one]; exact volume_nonzero _)

/-- The inverse metric is positive at every point of every configuration.
    The proof uses the actual inverse relation in the metric record. -/
theorem inverse_positive (z : Q) (x : Point) : (atPoint (g z).b x).PosDef := by
  have e : atPoint (g z).q x * atPoint (g z).b x = 1 := by
    ext i j
    have w := congrArg (eval x) (congrFun (congrFun (g z).reverse i) j)
    simpa [atPoint, Matrix.mul_apply, act, delta, Matrix.one_apply, apply_ite] using w
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_), fun u hu => ?_⟩
  · simpa only [atPoint, Matrix.of_apply, star_trivial] using congrArg (eval x) ((g z).sb j i)
  · have a : atPoint (g z).q x *ᵥ (atPoint (g z).b x *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    have n : atPoint (g z).b x *ᵥ u ≠ 0 := by
      intro g0
      rw [g0, Matrix.mulVec_zero] at a
      exact hu a.symm
    have p := (positive_definite z x).2 _ n
    rw [star_trivial, a, dotProduct_comm] at p
    rwa [star_trivial]

def gradientAt (f : R) (x : Point) : Point := fun i => eval x (chart.d i f)

theorem deform_energy (f : R) (z : Q) (x : Point) :
    eval x (chart.dir ((g z).metricShift 1 f) f) =
      star (gradientAt f x) ⬝ᵥ (atPoint (g z).b x *ᵥ gradientAt f x) := by
  rw [star_trivial]
  simp only [Electric.Chart.dir, Metric.metricShift, applyVec, Metric.wedge, grad, Pi.sub_apply,
    Pi.smul_apply, Derivation.map_one_eq_zero, smul_eq_mul, one_mul, mul_zero, sub_zero,
    map_sum, map_mul, gradientAt, atPoint, Matrix.of_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A lapse with a nonzero gradient anywhere gives a negative real
    first variation on the volume smeared with the same lapse. -/
theorem deform_strict (f : R) (z : Q) {x : Point} (hx : gradientAt f x ≠ 0) :
    region.calculus.value z ((deform 1 f).S (smearedVolume f)) < 0 := by
  rw [deform_volume, volume_value, neg_lt_zero]
  apply avg_pos_of_point _ _ x
  · rw [map_mul, deform_energy]
    exact mul_pos ((inverse_positive z x).2 _ hx) (g_positive z x)
  · intro y
    rw [map_mul, deform_energy]
    exact mul_nonneg ((inverse_positive z y).posSemidef.2 _) (g_positive z y).le

theorem sine_gradient : gradientAt (sn 0) 0 ≠ 0 := by
  intro e
  have h := congrFun e 0
  simp [gradientAt, d_sn] at h

/-- In the order [H₁,H_f] = i D, the predicted value is strictly
    negative for f = sin x⁰ at every metric and scalar, including flat 0. -/
theorem volume_witness (z : Q) :
    (Complex.I * (Calculus.D (deform 1 (sn 0))
      (region.realWave (.atom (smearedVolume (sn 0))))).val z).re < 0 := by
  rw [Region.realWave, Calculus.D_wave]
  change (Complex.I * (-Complex.I * Domain.amp region.calculus.value _ _ z)).re < 0
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  simpa only [Domain.amp, Poly.ev_delta_atom, Poly.ev_delta_lit, Complex.ofReal_zero,
    mul_zero, add_zero, Complex.ofReal_re] using deform_strict (sn 0) z sine_gradient

theorem volume_response_ne (z : Q) :
    (Calculus.D (deform 1 (sn 0))
      (region.realWave (.atom (smearedVolume (sn 0))))).val z ≠ 0 := by
  intro h
  have e := volume_witness z
  rw [h, mul_zero, Complex.zero_re] at e
  exact e.false

#print axioms tangent_volume
#print axioms deform_volume
#print axioms spatial_volume_null
#print axioms spatial_no_faithful
#print axioms inverse_positive
#print axioms deform_energy
#print axioms deform_strict
#print axioms volume_witness
#print axioms volume_response_ne
end ADM.Quantum
