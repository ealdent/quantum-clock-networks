import HJMiniSpatial

/-!
# A nonzero quadratic momentum constraint

A shift along the propagation direction at twice the mode frequency
detects the self-coupling of a standing tensor wave.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 950000

def doubleShift (k : ℕ) : Vec R := ![mode (2*k), 0, 0]

theorem sine_product (k : ℕ) :
    mode k * chart.d 0 (mode k) = ((k : ℝ)/2) • mode (2*k) := by
  apply eval_ext
  intro x
  have h : HasDerivAt (fun t : ℝ => (k : ℝ) * (x + t • axis 0) 0) (k : ℝ) 0 := by
    simpa [axis, smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (k : ℝ))
  have e := (hasDerivAt_axis 0 (mode k) x 0).unique h.sin
  simp only [zero_smul, add_zero] at e
  rw [map_mul, map_smul, e, smul_eq_mul, mode_eval, mode_eval,
    show ((2*k : ℕ) : ℝ) * x 0 = 2 * ((k : ℝ) * x 0) by push_cast; ring,
    Real.sin_two_mul]
  ring

private theorem entries (k : ℕ) (b d : ℝ) :
    polarization k b d =
      ![![0,0,0], ![0,b • mode k,d • mode k], ![0,d • mode k,-b • mode k]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact zero_smul ℝ (mode k)

theorem source_density (k : ℕ) (b d : ℝ) (hu : b^2+d^2 = 1) :
    pair (polarization k b d) (lie chart (doubleShift k) (polarization k b d)) =
      (k : ℝ) • (mode (2*k) * mode (2*k)) := by
  rw [entries]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (sine_product k)
  simp only [map_mul, map_smul, smul_eq_mul] at e
  simp [pair, lie, doubleShift, Fin.sum_univ_three, Derivation.map_smul, smul_eq_mul]
  linear_combination
    2 * eval x (mode (2*k)) * eval x (mode k) * eval x (chart.d 0 (mode k)) * hu +
    2 * eval x (mode (2*k)) * e

theorem source_pairing (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2+d^2 = 1) :
    let v := polarizedMode k b d
    pairing v (liePacked (doubleShift k) v) = (k : ℝ)/2 := by
  change pairing (pack (polarization k b d, 0))
    (pack (Symbol.dv chart (doubleShift k) (polarization k b d, 0))) = _
  rw [pairing_pack, Symbol.test, Symbol.contract, Symbol.dv, zero_mul, add_zero,
    source_density k b d hu]
  change avg ((k : ℝ) • (mode (2*k) * mode (2*k))) = _
  rw [map_smul, mode_square_avg (by omega : 0 < 2*k), smul_eq_mul]
  ring

#print axioms sine_product
#print axioms source_density
#print axioms source_pairing

end ADM.Quantum.HJ.Mini
