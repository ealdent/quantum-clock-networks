import ADMPotential
import ADMVolumeSpatial
import SplitScalar

/-!
# The scalar part of the potential Hessian detects the lapse

A symmetric combination of mixed variations cancels every interaction
and the derivatives of the lapse used in the test. It leaves the positive
Dirichlet energy weighted by the square of the original lapse.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler Resonance
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 780000

private theorem scalar_inc (z : Q) (a : R) :
    region.velocity z scalar (inc a) = a := by
  rw [velocity_scalar, inc_sym, inc, unpack_pack]

private theorem change_scalar (u : Interaction) (a : R) :
    region.linearChange (inc a) u.val = u.slope * region.constant a := by
  apply region.extForm
  intro z
  rw [Region.read_change, u.field, scalar_inc, map_mul, Region.read_const]

/-- No second derivative of a one-variable potential has to be supplied. -/
theorem scalar_slope_velocity (u : Interaction) (z : Q) (a : R) :
    region.velocity z u.slope (inc a) = region.velocity z u.slope (inc 1) * a := by
  have h := region.second_symm z (inc a) (inc 1) u.val
  simpa only [change_scalar, Region.velocity_mul, Region.velocity_const, Region.read_const,
    mul_zero, add_zero, mul_one] using h

private def flux (z : Q) (a b : R) : R :=
  dot (grad chart a) (applyVec (g z).b (grad chart b))

private theorem scalar_first (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (a : R) :
    pairing (region.mom z (potentialDensity u Λ N)) (inc a) =
      avg (N * (g z).v * (region.read z u.slope * a + flux z a (phi z))) := by
  have hz : both (g z).b 0 = 0 := by rw [both_act, zero_act, act_zero]
  have hd : (g z).divCov 0 = 0 := by
    funext i
    simp [Metric.divCov, Metric.cov, dT, act_zero, zero_act]
  have ha : applyVec (g z).b (grad chart 0) = 0 := by
    funext i
    simp [applyVec, grad]
  have ho : dot (grad chart N) 0 = 0 := by simp [dot]
  rw [derivative_potential, inc_sym, inc, unpack_pack]
  simp only [Metric.dPotential, hz, Metric.potentialLocal, Metric.dv, pair_zero, zero_pair,
    hd, ha, sub_zero, smul_zero, ho, mul_zero, zero_mul, zero_add, add_zero]
  change avg (N * ((g z).v * (region.read z u.slope * a)) + N * ((g z).v * flux z a (phi z))) = _
  congr 1
  ring

private theorem flux_line (z : Q) (a f b : R) (t : ℝ) :
    flux z a (f + t • b) = flux z a f + t • flux z a b := by
  simp only [flux, dot, grad, applyVec, map_add, Derivation.map_smul, mul_add,
    mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum]

private theorem scalar_move (z : Q) (f : R) (t : ℝ) :
    region.move z (inc f) t = Resonance.slice z (phi z + t • f) := by
  simpa only [slice_self] using slice_move z (phi z) f t

/-- Scalar Hessian for an arbitrary lapse, background, interaction and Λ. -/
theorem potential_hess_scalar (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (a b : R) :
    pairing (region.hess z (potentialDensity u Λ N) (inc b)) (inc a) =
      avg (N * (g z).v * (region.velocity z u.slope (inc 1) * b * a +
        dot (grad chart a) (applyVec (g z).b (grad chart b)))) := by
  have d := region.second_var z (potentialDensity u Λ N) (inc b) (inc a)
  simp_rw [scalar_first, scalar_move] at d
  have s := (region.jet z u.slope (inc b)).base
  rw [scalar_slope_velocity] at s
  simp_rw [scalar_move] at s
  have j := ((Variation.const (N * (g z).v)).mul
    ((s.mul (Variation.const a)).add (Variation.line (flux z a (phi z)) (flux z a b)))).average
  simp only [zero_mul, zero_add, mul_zero, add_zero] at j
  apply d.unique
  change HasDerivAt (fun t : ℝ => avg (N * (g z).v *
    (region.read (Resonance.slice z (phi z + t • b)) u.slope * a +
      flux z a (phi z + t • b)))) _ 0
  simp_rw [flux_line]
  exact j

/-- The scalar kinetic part of the Hessian can be isolated by three
mixed tests. Choosing the second profile proportional to the lapse
makes the weight nonnegative even for sign-changing lapses. -/
theorem potential_hess_energy (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (f : R) :
    2 * pairing (region.hess z (potentialDensity u Λ N) (inc (N * f))) (inc f) -
      pairing (region.hess z (potentialDensity u Λ N) (inc (N * f * f))) (inc 1) -
      pairing (region.hess z (potentialDensity u Λ N) (inc (f * f))) (inc N) =
    2 * avg (N ^ 2 * (g z).v * chart.dir ((g z).metricShift 1 f) f) := by
  have hw : Metric.wedge chart 1 f = grad chart f := by
    funext i
    simp [Metric.wedge, grad, Derivation.map_one_eq_zero]
  have he : chart.dir ((g z).metricShift 1 f) f =
      dot (grad chart f) (applyVec (g z).b (grad chart f)) := by
    change dot ((g z).metricShift 1 f) (grad chart f) = _
    rw [dot_comm, Metric.metricShift, hw]
  have ho (X : Vec R) : dot (grad chart 1) X = 0 := by
    simp [dot, grad, Derivation.map_one_eq_zero]
  rw [potential_hess_scalar, potential_hess_scalar, potential_hess_scalar, ho, he,
    two_mul, two_mul, ← map_add, ← map_sub, ← map_sub, ← map_add]
  apply congrArg avg
  simp only [grad_mul, apply_add, apply_mul, dot_add, dot_mul, dot_sym (g z).sb (grad chart N)]
  ring

private theorem detector_positive (z : Q) (N : R) (hne : N ≠ 0) :
    ∃ f, 0 < avg (N ^ 2 * (g z).v * chart.dir ((g z).metricShift 1 f) f) := by
  obtain ⟨x, hx⟩ : ∃ x, eval x N ≠ 0 := by
    by_contra! e
    exact hne (eval_ext (fun x => by rw [map_zero, e]))
  let f := translate (-x) (sn 0)
  have hg : gradientAt f x ≠ 0 := by
    have eq : gradientAt f x = gradientAt (sn 0) 0 := by
      funext i
      simp only [gradientAt, f, d_translate, eval_translate, add_neg_cancel]
    rw [eq]
    exact sine_gradient
  refine ⟨f, avg_pos_of_point _ ?_ x ?_⟩
  · intro y
    rw [map_mul, map_mul, map_pow, deform_energy]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (g_positive z y).le)
      ((inverse_positive z y).posSemidef.2 _)
  · rw [map_mul, map_mul, map_pow, deform_energy]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hx) (g_positive z x)) ((inverse_positive z x).2 _ hg)

/-- At every admissible configuration every nonzero real lapse has
a nonzero potential Hessian, already on the pure scalar directions. -/
theorem potential_hess_ne_lapse (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (hN : N ≠ 0) :
    ∃ a b : R, pairing (region.hess z (potentialDensity u Λ N) (inc a)) (inc b) ≠ 0 := by
  obtain ⟨f, hf⟩ := detector_positive z N hN
  by_contra! h
  have e := potential_hess_energy u Λ N z f
  rw [h, h, h, mul_zero, sub_zero, sub_zero] at e
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) hf).ne e

theorem potential_hess_ne (u : Interaction) (Λ : ℝ) (z : Q) :
    ∃ v w : Fields J, pairing (region.hess z (potentialDensity u Λ 1) v) w ≠ 0 := by
  obtain ⟨a, b, h⟩ := potential_hess_ne_lapse u Λ 1 z one_ne_zero
  exact ⟨inc a, inc b, h⟩

#print axioms scalar_slope_velocity
#print axioms potential_hess_scalar
#print axioms potential_hess_energy
#print axioms potential_hess_ne_lapse
#print axioms potential_hess_ne
end ADM.Quantum
