import HJCyclic
import SplitScalar

/-!
# Scalar eigenmodes of the full ADM potential Hessian

The tests include arbitrary metric and scalar variations. At the flat
zero-scalar configuration the metric part of the scalar response is
quadratic, so the linear term is exactly the positive scalar Laplacian.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

/-- All integer spatial frequencies in one torus direction. -/
def mode (k : ℕ) : R :=
  ⟨fun x => Real.sin ((k : ℝ) * x 0),
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : I))).sin, by
      intro i x
      by_cases h : i = 0 <;> simp [axis, h, mul_add, Real.sin_add_nat_mul_two_pi]⟩

private def cosine (k : ℕ) : R :=
  ⟨fun x => Real.cos ((k : ℝ) * x 0),
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : I))).cos, by
      intro i x
      by_cases h : i = 0 <;> simp [axis, h, mul_add, Real.cos_add_nat_mul_two_pi]⟩

theorem mode_eval (k : ℕ) (x : Point) :
    eval x (mode k) = Real.sin ((k : ℝ) * x 0) := rfl

private theorem cosine_eval (k : ℕ) (x : Point) :
    eval x (cosine k) = Real.cos ((k : ℝ) * x 0) := rfl

private theorem mode_line (k : ℕ) (i : I) (x : Point) :
    HasDerivAt (fun t : ℝ => (k : ℝ) * (x + t • axis i) 0)
      ((k : ℝ) * axis i 0) 0 := by
  simpa only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (axis i 0)).const_add (x 0)).const_mul (k : ℝ)

private theorem d_mode (k : ℕ) (i : I) :
    chart.d i (mode k) = if i = 0 then (k : ℝ) • cosine k else 0 := by
  apply eval_ext
  intro x
  have h := (hasDerivAt_axis i (mode k) x 0).unique (mode_line k i x).sin
  simp only [zero_smul, add_zero] at h
  rw [h]
  by_cases hi : i = 0 <;> simp [hi, axis, cosine_eval, mul_comm]

private theorem d_cosine (k : ℕ) :
    chart.d 0 (cosine k) = -(k : ℝ) • mode k := by
  apply eval_ext
  intro x
  have h := (hasDerivAt_axis 0 (cosine k) x 0).unique (mode_line k 0 x).cos
  simp only [zero_smul, add_zero] at h
  rw [h]
  simp [axis, mode_eval, mul_comm]

theorem mode_ne_zero {k : ℕ} (hk : 0 < k) : mode k ≠ 0 := by
  intro h
  have e := d_mode k 0
  rw [h, map_zero] at e
  have a := congrArg (eval 0) e
  simp [cosine_eval] at a
  exact (Nat.cast_ne_zero.mpr hk.ne') a.symm

theorem mode_pack_ne_zero {k : ℕ} (hk : 0 < k) : pack (0, mode k) ≠ 0 :=
  fun h => mode_ne_zero hk (congrFun h none)

theorem mode_energy (k : ℕ) (a : R) :
    avg (dot (grad chart a) (grad chart (mode k))) = (k : ℝ)^2 * avg (mode k * a) := by
  have e : dot (grad chart a) (grad chart (mode k)) =
      chart.d 0 (mode k) * chart.d 0 a := by
    simp [dot, grad, d_mode, mul_comm]
  have d : chart.d 0 (chart.d 0 (mode k)) = -((k : ℝ)^2) • mode k := by
    rw [d_mode, if_pos rfl, Derivation.map_smul, d_cosine, smul_smul, mul_neg, pow_two]
  have h := stokes 0 (a * chart.d 0 (mode k))
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, mul_comm a (mode k), neg_mul] at h
  rw [e]
  exact (neg_add_eq_zero.mp h).symm

private theorem flat_inverse (f : R) : (g (flat f)).b = delta := by
  have e := (g (flat f)).inverse
  rwa [flat_q, act_delta] at e

private theorem flat_volume (f : R) : (g (flat f)).v = 1 := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
  simp [det, delta]

private theorem flat_connection (f : R) : (g (flat f)).G = 0 := by
  change levi chart delta (g (flat f)).b = 0
  funext i j k
  simp [levi, firstKind, delta, apply_ite]

private theorem flat_ricci (f : R) : ricci chart (g (flat f)).G = 0 := by
  rw [flat_connection]
  funext i j
  simp [ricci, jac, dT, trace, diag, slice, zero_act, Finset.sum_apply]

private def contraction (A : Tensor R) (f : R) : R :=
  pair A (outer (grad chart f) (grad chart f))

private def stress (A : Tensor R) (f : R) : R :=
  half R * (half R * pair delta A * contraction delta f - contraction A f)

private theorem contraction_scale (t : ℝ) (A : Tensor R) (f : R) :
    contraction A (t • f) = t • t • contraction A f := by
  simp only [contraction, pair, outer, grad, Derivation.map_smul, smul_mul_assoc,
    mul_smul_comm, ← Finset.smul_sum]

private theorem stress_scale (t : ℝ) (A : Tensor R) (f : R) :
    stress A (t • f) = (t ^ 2) • stress A f := by
  apply eval_ext
  intro x
  simp only [stress, contraction_scale, map_mul, map_sub, map_smul, smul_eq_mul]
  ring

private theorem scalar_projection (w : Fields J) : (unpack (project region.flip w)).2 = w none := by
  change (2 : ℝ)⁻¹ • (w none + w none) = _
  rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private theorem flat_response (f : R) (w : Fields J) :
    pairing (region.mom (flat f) (U 1)) w =
      avg (stress (unpack (project region.flip w)).1 f +
        dot (grad chart (w none)) (grad chart f)) := by
  have h₁ : grad chart 1 = 0 := funext fun _ => Derivation.map_one_eq_zero _
  have hd (X : Vec R) : dot 0 X = 0 := by simp [dot]
  have ha (X : Vec R) : applyVec delta X = X := by
    funext i
    simp [applyVec, delta]
  change pairing (region.mom (flat f) (potentialDensity (Interaction.const 0) 0 1)) w = _
  rw [derivative_potential]
  simp only [Metric.dPotential, scalar_projection, flat_inverse, delta_both, h₁, hd, ha,
    Metric.potentialLocal, Metric.dv, flat_q, flat_volume, Metric.ric, flat_ricci, pair_zero,
    Metric.normGrad, Interaction.state, Interaction.const, flat_phi, constR, map_zero,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero]
  rfl

/-- The formula is tested against unrestricted packed fields, including
metric perturbations. Their contribution starts at degree two. -/
private theorem response_line (f : R) (w : Fields J) (t : ℝ) :
    pairing (region.mom (region.move (flat 0) (pack (0,f)) t) (U 1)) w =
      t ^ 2 * avg (stress (unpack (project region.flip w)).1 f) +
        t * avg (dot (grad chart (w none)) (grad chart f)) := by
  have h : region.move (flat 0) (pack (0,f)) t = flat (0 + t • f) :=
    Resonance.slice_move (flat 0) 0 f t
  have e : dot (grad chart (w none)) (grad chart (t • f)) =
      t • dot (grad chart (w none)) (grad chart f) := by
    simp only [dot, grad, Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum]
  rw [h, zero_add, flat_response, stress_scale, e, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

theorem U_mom_flat : region.mom (flat 0) (U 1) = 0 := by
  apply pairing_separates
  intro w
  simpa only [Region.start, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] using
    response_line 0 w 0

theorem U_hess_scalar (f : R) (w : Fields J) :
    pairing (region.hess (flat 0) (U 1) (pack (0, f))) w =
      avg (dot (grad chart (w none)) (grad chart f)) := by
  have h := region.second_var (flat 0) (U 1) (pack (0,f)) w
  simp_rw [response_line] at h
  have s := (hasDerivAt_id' (0 : ℝ)).pow 2
  have d := (s.mul_const (avg (stress (unpack (project region.flip w)).1 f))).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (avg (dot (grad chart (w none)) (grad chart f))))
  simpa using h.unique d

theorem U_hess_mode (k : ℕ) :
    region.hess (flat 0) (U 1) (pack (0, mode k)) =
      ((k : ℝ)^2) • pack (0, mode k) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, LinearMap.smul_apply,
    smul_eq_mul, U_hess_scalar, mode_energy]
  simp only [pairing_def, Fintype.sum_option, pack, Pi.zero_apply,
    zero_mul, map_zero, Finset.sum_const_zero, add_zero]

#print axioms mode_eval
#print axioms mode_ne_zero
#print axioms mode_pack_ne_zero
#print axioms mode_energy
#print axioms U_mom_flat
#print axioms U_hess_scalar
#print axioms U_hess_mode
end ADM.Quantum.HJ
