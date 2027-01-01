import TorusPacketFixed

/-! # Exponential tilting of the total occupation of a coherent state -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Capped
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {R : Finset AllMode} {C h : ℝ}

theorem squareSummable (hs : ∀ i, i ∉ R → α i = 0) : SquareSummable α := by
  apply summable_of_ne_finset_zero (s := R)
  intro i hi
  simp [hs i hi]

theorem power_pos (ha : SquareSummable α) (hne : α ≠ 0) : 0 < power α := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ha.tsum_pos (fun _ => sq_nonneg _) i (sq_pos_of_pos (norm_pos_iff.mpr hi))

/-- Upper-tail rate for mean P/h and threshold C/h. -/
def rate (P C : ℝ) := C * Real.log (C / P) - (C - P)

theorem rate_pos {P : ℝ} (hp : 0 < P) (hc : P < C) : 0 < rate P C := by
  have hC := hp.trans hc
  have hu := Real.log_lt_sub_one_of_pos (div_pos hp hC) ((div_lt_one hC).mpr hc).ne
  rw [← inv_div, Real.log_inv] at hu
  have hv := mul_lt_mul_of_pos_left hu hC
  rw [mul_sub, inv_div, mul_div_cancel₀ _ hC.ne', mul_one] at hv
  unfold rate
  linarith only [hv]

def tilt (α : Labels) (C : ℝ) : Labels := Real.sqrt (C / power α) • α

theorem tilt_sum (ha : SquareSummable α) (C : ℝ) : SquareSummable (tilt α C) := by
  unfold SquareSummable tilt
  simp only [Pi.smul_apply, norm_smul, mul_pow]
  exact ha.mul_left _

theorem tilt_power (hp : 0 < power α) (hc : power α < C) : power (tilt α C) = C := by
  have ht := div_pos (hp.trans hc) hp
  unfold tilt
  rw [power]
  simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ht.le, tsum_mul_left]
  exact div_mul_cancel₀ _ hp.ne'

theorem coeff_scale (μ : AllOcc) (z : Labels) (t : ℝ) :
    ‖coeff μ (t • z)‖ ^ 2 = (t ^ 2) ^ μ.card * ‖coeff μ z‖ ^ 2 := by
  have he : Bargmann.mono μ (t • z) = (t : ℂ) ^ μ.card * Bargmann.mono μ z := by
    induction μ using Multiset.induction_on with
    | empty => simp
    | cons i μ ih =>
      rw [Bargmann.mono_cons, Bargmann.mono_cons, ih, Pi.smul_apply, Complex.real_smul,
        Multiset.card_cons, pow_succ]
      ring
  rw [coeff, he, mul_div_assoc, ← coeff, norm_mul, mul_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, ← pow_mul, mul_comm μ.card, pow_mul, sq_abs]

/-- Beyond the cap, every occupation weight is dominated by the same
exponentially small factor times the weight at total intensity C. -/
theorem upper (ha : SquareSummable α) (hp : 0 < power α) (hc : power α < C)
    (hh : 0 < h) {μ : AllOcc} (ht : C < (μ.card : ℝ) * h) :
    ‖Fixed.original α ha h μ‖ ^ 2 ≤ Real.exp (-rate (power α) C / h) *
      ‖Fixed.original (tilt α C) (tilt_sum ha C) h μ‖ ^ 2 := by
  have hq := div_pos (hp.trans hc) hp
  have hl := Real.log_pos ((one_lt_div hp).mpr hc)
  have he : Fixed.label (tilt α C) h = Real.sqrt (C / power α) • Fixed.label α h :=
    smul_comm _ _ _
  have hpow : (C / power α) ^ μ.card = Real.exp ((μ.card : ℝ) * Real.log (C / power α)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  rw [Fixed.coefficient_sq ha hh, Fixed.coefficient_sq _ hh, tilt_power hp hc,
    he, coeff_scale, Real.sq_sqrt hq.le, hpow, ← mul_assoc, ← mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ hh).mp
  simp only [neg_mul, add_mul, div_mul_cancel₀ _ hh.ne', rate]
  linarith only [mul_lt_mul_of_pos_right ht hl]

#print axioms rate_pos
#print axioms upper
end ADM.Quantum.AntiWick.Infinite.Packet.Capped
