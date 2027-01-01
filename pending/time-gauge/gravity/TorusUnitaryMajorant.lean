import TorusUnitaryDuhamel

/-! # One signed analytic-vector step with a uniform error. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Core
attribute [local instance] Path.realE
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a M d : ℝ} {l : Filter ι}

/-- A summable majorant for a short interval. -/
def term (M : ℝ) (k : ℕ) (r : ℝ) := 2 * M^k / (k.factorial : ℝ) * r^k

theorem term_nn (hM : 0 ≤ M) (k : ℕ) (hr : 0 ≤ d) : 0 ≤ term M k d := by
  unfold term
  positivity

theorem derivative (M : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (term M (k+1)) (M * term M k r) r := by
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  unfold term
  convert ((hasDerivAt_id' r).pow (k+1)).const_mul
    (2 * M^(k+1) / ((k+1).factorial:ℝ)) using 1
  simp only [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel, pow_succ]
  have hp : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp

omit [CompleteSpace E] in
theorem integrate_step (k : ℕ) {f g : ℝ → E} (hf : ∀ r, HasDerivAt f (g r) r)
    (hz : f 0 = 0) {b ε : ℝ} (hb : 0 ≤ b) (he : 0 ≤ ε) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : ∀ r ∈ Ico 0 d, ‖g r‖ ≤ (M * term M k r + ε) * b) :
    ‖f d‖ ≤ (term M (k+1) d + ε) * b := by
  let B : ℝ → ℝ := fun r => (term M (k+1) r + r * ε) * b
  have hB (r : ℝ) : HasDerivAt B ((M * term M k r + ε) * b) r := by
    simpa only [one_mul] using ((derivative M k r).add ((hasDerivAt_id' r).mul_const ε)).mul_const b
  have h0 : ‖f 0‖ ≤ B 0 := by simp [hz,B,term]
  have h1 : Continuous f := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
  exact (image_norm_le_of_norm_deriv_right_le_deriv_boundary h1.continuousOn
    (fun r _ => (hf r).hasDerivWithinAt) h0 hB h (right_mem_Icc.mpr hd)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_left he hd')) hb)
theorem geometric (hM : 0 ≤ M) (hd : 0 ≤ d) (k : ℕ)
    (h : M * d * Real.exp 1 ≤ k * (1 / 2 : ℝ)) :
    term M k d ≤ 2 * (1/2:ℝ)^k := by
  have he := Real.exp_pos 1
  have h' : M * d ≤ k / Real.exp 1 * (1/2:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    exact h
  have hz := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  rw [show Real.exp (k:ℝ) = Real.exp 1 ^ k by rw [←Real.exp_nat_mul,mul_one]] at hz
  calc
    term M k d = 2 * ((M*d)^k / (k.factorial:ℝ)) := by unfold term; rw [mul_pow]; ring
    _ ≤ 2 * (((k:ℝ) / Real.exp 1 * (1/2))^k / (k.factorial:ℝ)) := by
      gcongr
    _ = 2 * (((k:ℝ)^k / (k.factorial:ℝ)) / Real.exp 1 ^ k * (1/2)^k) := by
      rw [mul_pow,div_pow]; ring
    _ ≤ 2 * (1/2:ℝ)^k := by
      have hl := (div_le_one (pow_pos he k)).mpr hz
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hl) (by norm_num)

#print axioms term_nn
#print axioms derivative
#print axioms integrate_step
#print axioms geometric

end Core

end ADM.Quantum.TorusUnitary
