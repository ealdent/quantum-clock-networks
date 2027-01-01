import ADMDustPower

/-!
# A unit-lapse witness for every scalar interaction

At a flat metric and a sine scalar, let the metric change by the
constant trace-free matrix diag(1,−1,0). The volume and scalar do
not change to first order. The only surviving potential derivative
comes from the inverse metric in the scalar gradient.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

def dustShear : Tensor R := Torus.block 1 (-1) 0 0

theorem dustShear_sym : Sym dustShear := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem dustShear_trace : pair delta dustShear = 0 := by
  simp [pair, delta, dustShear, Torus.block, Fin.sum_univ_three]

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

private theorem shear_gradient :
    pair dustShear (outer (grad chart (sn 0)) (grad chart (sn 0))) = cs 0 ^ 2 := by
  rw [Torus.grad_f]
  simp [pair, dustShear, Torus.block, outer, Fin.sum_univ_three, Torus.c, pow_two]

private theorem shear_local (u : Interaction) (Λ : ℝ) :
    (g (flat (sn 0))).potentialLocal (u.state (flat (sn 0))) Λ dustShear 0 =
      (-1 / 2 : ℝ) • (cs 0 ^ 2) := by
  have dv : (g (flat (sn 0))).dv dustShear = 0 := by
    rw [Metric.dv, flat_q, dustShear_trace, mul_zero]
  rw [Metric.potentialLocal, dv, flat_volume, flat_ricci, pair_zero,
    show (u.state (flat (sn 0))).φ = sn 0 from rfl, shear_gradient]
  apply eval_ext
  intro x
  simp only [map_add, map_zero, map_mul, map_one, map_smul, map_sub, smul_eq_mul]
  rw [show eval x (half R) = 1 / 2 from rfl]
  ring

/-- This witness is independent of the scalar potential, all its
couplings, and the cosmological constant. -/
theorem dust_direction (u : Interaction) (Λ : ℝ) :
    region.calculus.dirAt (flat (sn 0)) (pack (dustShear,0)) (normal u Λ 1).U = -1 / 4 := by
  change pairing (region.mom (flat (sn 0)) (potentialDensity u Λ 1)) (pack (dustShear,0)) = _
  rw [derivative_potential, project_pack _ dustShear_sym, unpack_pack]
  have h₁ : grad chart 1 = 0 := funext fun _ => Derivation.map_one_eq_zero _
  have h₀ : grad chart 0 = 0 := funext fun _ => map_zero _
  have hd (X : Vec R) : dot 0 X = 0 := by simp [dot]
  simp only [Metric.dPotential, flat_inverse, delta_both, h₁, h₀, hd, mul_zero,
    one_mul, add_zero, shear_local, map_smul, smul_eq_mul]
  change (-1 / 2 : ℝ) * avg (cs 0 ^ 2) = _
  rw [Torus.avg_sq]
  norm_num

theorem dustPower_shear (u : Interaction) (Λ : ℝ) (n : ℕ) :
    region.calculus.val (flat (sn 0)) (region.calculus.frozen (flat (sn 0))
      (List.replicate n (pack (dustShear,0))) ((normal u Λ 1).unitIter n)) =
        (n.factorial : ℝ) * (-1 / 4 : ℝ) ^ n := by
  rw [dustPower_top, dust_direction]

theorem dustPower_free (u : Interaction) (Λ : ℝ) : LinearIndependent ℂ (dustPower u Λ) :=
  dustPower_independent u Λ ⟨_, _, (dust_direction u Λ).trans_ne (by norm_num)⟩

#print axioms dustShear_sym
#print axioms dustShear_trace
#print axioms dust_direction
#print axioms dustPower_shear
#print axioms dustPower_free
end ADM.Quantum
