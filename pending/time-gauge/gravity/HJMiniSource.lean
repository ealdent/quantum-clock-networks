import HJMiniObstruction

/-!
# Longitudinal source for an arbitrary spatial shift

The quadratic momentum obstruction is a derivative of the mode intensity
along the direction of propagation.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 950000

private theorem transverse (k : ℕ) {i : I} (hi : i ≠ 0) : chart.d i (mode k) = 0 := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (mode k) x 0
  simp only [zero_smul, add_zero] at h
  have e (t : ℝ) : eval (x + t • axis i) (mode k) = eval x (mode k) := by
    simp [mode_eval, axis, hi]
  simp_rw [e] at h
  rw [map_zero]
  exact h.unique (hasDerivAt_const _ _)

theorem entries_mode (k : ℕ) (b d : ℝ) :
    polarization k b d =
      ![![0,0,0], ![0,b • mode k,d • mode k], ![0,d • mode k,-b • mode k]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact zero_smul ℝ (mode k)

theorem shift_density (k : ℕ) (b d : ℝ) (hu : b^2+d^2 = 1) (X : Vec R) :
    pair (polarization k b d) (lie chart X (polarization k b d)) =
      X 0 * chart.d 0 (mode k * mode k) +
        2 * ((mode k * mode k) * chart.d 1 (X 1) + (mode k * mode k) * chart.d 2 (X 2)) := by
  rw [entries_mode]
  apply eval_ext
  intro x
  simp [pair, lie, Fin.sum_univ_three, Derivation.map_smul, Derivation.leibniz,
    transverse k (by decide : (1 : I) ≠ 0), transverse k (by decide : (2 : I) ≠ 0),
    smul_eq_mul, map_ofNat]
  linear_combination
    (2 * eval x (X 0) * eval x (mode k) * eval x (chart.d 0 (mode k)) +
      2 * eval x (mode k)^2 * (eval x (chart.d 1 (X 1)) + eval x (chart.d 2 (X 2)))) * hu

private theorem transverse_avg (k : ℕ) (X : Vec R) {i : I} (hi : i ≠ 0) :
    avg ((mode k * mode k) * chart.d i (X i)) = 0 := by
  have h := stokes i ((mode k * mode k) * X i)
  simpa only [Derivation.leibniz, transverse k hi, smul_eq_mul, mul_zero, add_zero] using h

theorem shift_source (k : ℕ) (b d : ℝ) (hu : b^2+d^2 = 1) (X : Vec R) :
    let v := polarizedMode k b d
    pairing v (liePacked X v) = -avg ((mode k * mode k) * chart.d 0 (X 0)) := by
  change pairing (pack (polarization k b d, 0))
    (pack (Symbol.dv chart X (polarization k b d, 0))) = _
  rw [pairing_pack, Symbol.test, Symbol.contract, Symbol.dv, zero_mul, add_zero,
    shift_density k b d hu X]
  change avg _ = _
  rw [two_mul, map_add, map_add, map_add, transverse_avg k X (by decide : (1 : I) ≠ 0),
    transverse_avg k X (by decide : (2 : I) ≠ 0), add_zero, add_zero, add_zero]
  have h := stokes 0 (X 0 * (mode k * mode k))
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at h
  linarith

#print axioms shift_density
#print axioms shift_source

end ADM.Quantum.HJ.Mini
