import DustSpeed

/-! # Varying the dust profile at fixed ADM fields

These are variations of genuine smooth fields, with differentiated
estimates at every finite spatial derivative order.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler Filter
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

theorem B_smul (T : R) (t : ℝ) : B (t • T) = t^2 • B T := by
  rw [B, dot_smul, dot_symm, dot_smul, B, smul_smul, pow_two]

theorem radial_speed (T : R) (t : ℝ) (z : Q) (x : Point) :
    eval x (region.read z (speedInv (t • T))) =
      (Real.sqrt (1 + t^2 * eval x (region.read z (B T))))⁻¹ := by
  rw [read_speedInv, B_smul, map_add, map_one, map_smul, map_add, map_one, map_smul, smul_eq_mul]

private theorem quadratic (a b c : R) :
    JetVariation (fun t : ℝ => a + (2*t) • b + t^2 • c) (2*b) := by
  have h := (JetVariation.line a ((2:ℝ) • b)).add
    ((JetVariation.line (0:R) (1:R)).mul (JetVariation.line 0 c))
  rw [two_mul, ← two_smul ℝ]
  simpa only [zero_smul, zero_add, mul_zero, zero_mul, add_zero, smul_mul_assoc,
    one_mul, smul_smul, mul_comm _ (2:ℝ), pow_two] using h

theorem B_variation (T f : R) (z : Q) :
    JetVariation (fun t : ℝ => region.read z (B (T + t • f)))
      (2 * region.read z (dot T f)) := by
  simp only [B_add, map_add, map_smul]
  exact quadratic _ _ _

theorem speedInv_variation (T f : R) (z : Q) :
    JetVariation (fun t : ℝ => region.read z (speedInv (T + t • f)))
      (region.read z (-(speedInv T ^ 3 * dot T f))) := by
  have h : JetVariation (fun t : ℝ => region.read z (1 + B (T + t • f)))
      (2 * region.read z (dot T f)) := by
    simp only [map_add, map_one]
    simpa only [zero_add] using (JetVariation.const (1:R)).add (B_variation T f z)
  have j := h.invSqrt (G := fun t => region.read z (speedInv (T + t • f)))
    (one_B_pos _ z) (Eventually.of_forall fun _ => read_speedInv _ _)
  simp only [zero_smul, add_zero] at j
  refine Eq.mp (congrArg (JetVariation (fun t : ℝ => region.read z (speedInv (T + t • f)))) ?_) j
  apply eval_ext
  intro x
  simp only [map_pow, map_smul, map_mul,
    show ∀ a : L, region.read z (-a) = -region.read z a from fun _ => rfl,
    show ∀ a : R, eval x (-a) = -eval x a from fun _ => rfl, map_ofNat, smul_eq_mul]
  ring

#print axioms radial_speed
#print axioms B_variation
#print axioms speedInv_variation
end ADM.Quantum.Dust
