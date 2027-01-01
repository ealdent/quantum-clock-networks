import GravConditionalResolution

/-! # Recover the signed phase from two finite-window probabilities -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

/-- Inversion at offsets zero and one. -/
def decode (p q : ℝ) : ℝ := (p⁻¹ - q⁻¹ + 1) / 2

theorem decode_exact (a : ℝ) : decode (response 0 a) (response 1 a) = a := by
  simpa only [decode,zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow,mul_one]
    using invert zero_ne_one a

theorem decode_limit (k τ : ℝ) :
    Tendsto (fun δ => decode (frequency k 0 τ δ) (frequency k 1 τ δ))
      (𝓝[>] 0) (𝓝 (k*τ)) := by
  have a := (frequency_limit k 0 τ).inv₀ (response_positive _ _).ne'
  have b := (frequency_limit k 1 τ).inv₀ (response_positive _ _).ne'
  have e := ((a.sub b).add_const 1).div_const 2
  unfold decode
  convert e using 2
  exact (decode_exact _).symm

private theorem inv_bound {m x p ε : ℝ} (hm : 0 < m) (hx : m ≤ x)
    (hε : ε ≤ m/2) (hp : |p-x| ≤ ε) :
    |p⁻¹ - x⁻¹| ≤ 2*ε/m^2 := by
  have hx' := hm.trans_le hx
  have hp' : m / 2 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp₀ : 0 < p := lt_of_lt_of_le (half_pos hm) hp'
  have h : m^2 ≤ 2*(p*x) := by nlinarith [mul_le_mul hp' hx hm.le hp₀.le]
  rw [inv_sub_inv hp₀.ne' hx'.ne',abs_div,abs_sub_comm x p,
    abs_of_pos (mul_pos hp₀ hx'),div_le_div_iff₀ (mul_pos hp₀ hx') (sq_pos_of_pos hm)]
  calc
    _ ≤ ε * (2*(p*x)) := mul_le_mul hp h (sq_nonneg _) ((abs_nonneg _).trans hp)
    _ = _ := by ring

theorem decode_bound {m a p q ε : ℝ} (hm : 0 < m)
    (h₀ : m ≤ response 0 a) (h₁ : m ≤ response 1 a) (hε : ε ≤ m/2)
    (hp : |p - response 0 a| ≤ ε) (hq : |q - response 1 a| ≤ ε) :
    |decode p q - a| ≤ 2*ε/m^2 := by
  have b := (abs_sub (p⁻¹ - (response 0 a)⁻¹) (q⁻¹ - (response 1 a)⁻¹)).trans
    (add_le_add (inv_bound hm h₀ hε hp) (inv_bound hm h₁ hε hq))
  have e : decode p q - a =
      ((p⁻¹ - (response 0 a)⁻¹) - (q⁻¹ - (response 1 a)⁻¹))/2 := by
    calc
      _ = decode p q - decode (response 0 a) (response 1 a) := by rw [decode_exact]
      _ = _ := by unfold decode; ring
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

/-- The error budget combines finite clock width and any given measurement
error. No hypothesis on the sampling protocol is built into the estimate. -/
theorem calibrated {k τ δ η m p q : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (h₀ : m ≤ response 0 (k*τ)) (h₁ : m ≤ response 1 (k*τ))
    (hp : |p - frequency k 0 τ δ| ≤ η) (hq : |q - frequency k 1 τ δ| ≤ η)
    (hsmall : η + |k| * δ ≤ m/2) :
    |decode p q - k*τ| ≤ 2*(η + |k| * δ)/m^2 := by
  have h (z r : ℝ) (hz : |z - frequency k r τ δ| ≤ η) :
      |z - response r (k*τ)| ≤ η + |k| * δ :=
    (abs_sub_le z _ _).trans (add_le_add hz (frequency_bound k r τ hδ))
  exact decode_bound hm h₀ h₁ hsmall (h p 0 hp) (h q 1 hq)

#print axioms decode_limit
#print axioms calibrated
end ADM.Quantum.GravJoint.Conditional
