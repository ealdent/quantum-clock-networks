import TorusCappedPacketWindow

/-! # Exponentially small loss in the normalized neutral state -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Capped
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {R : Finset AllMode} {C h : ℝ}

def gap (P C : ℝ) := min P (rate P C)

theorem gap_pos {P : ℝ} (hp : 0 < P) (hc : P < C) : 0 < gap P C :=
  lt_min hp (rate_pos hp hc)

theorem vacuum_entry : vacuum.val 0 = 1 := by
  rw [← basis_left]
  change ⟪vacuum, vacuum⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, vacuum_unit]
  simp

/-- The two discarded parts are bounded by multiples of probability
weights. One is concentrated at the vacuum, the other is a tilted law. -/
theorem discarded (ha : SquareSummable α) (hs : ∀ i, i ∉ R → α i = 0)
    (hp : 0 < power α) (hc : power α < C) (hh : 0 < h) {μ : AllOcc}
    (hm : μ ∉ window R ⌊C / h⌋₊) :
    ‖Fixed.original α ha h μ‖ ^ 2 ≤ Real.exp (-gap (power α) C / h) *
      (‖vacuum.val μ‖ ^ 2 + ‖Fixed.original (tilt α C) (tilt_sum ha C) h μ‖ ^ 2) := by
  by_cases hx : Fixed.original α ha h μ = 0
  · rw [hx, norm_zero, zero_pow (by decide)]
    positivity
  by_cases hz : μ = 0
  · subst μ
    have he : ‖Fixed.original α ha h 0‖ ^ 2 = Real.exp (-(power α / h)) := by
      rw [Fixed.coefficient_sq ha hh]
      simp [coeff, factorials]
    rw [he, vacuum_entry, norm_one, one_pow, ← neg_div]
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_right (sq_nonneg _)))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) hh.le)
  have ht : C < (μ.card : ℝ) * h := by
    refine lt_of_not_ge fun hu => hm (mem_window.mpr
      ⟨Multiset.card_pos.mpr hz, original_support ha hs hx, ?_⟩)
    exact Nat.le_floor ((le_div_iff₀ hh).mpr hu)
  refine (upper ha hp hc hh ht).trans (mul_le_mul ?_ (le_add_of_nonneg_left (sq_nonneg _))
    (sq_nonneg _) (Real.exp_pos _).le)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) hh.le)

theorem norm_sum (x : Space) : HasSum (fun μ => ‖x μ‖ ^ 2) (‖x‖ ^ 2) := by
  have ht : ‖x‖ ^ 2 = ∑' μ, ‖x μ‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  have hs : Summable (fun μ => ‖x μ‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  rw [ht]
  exact hs.hasSum

theorem raw_distance (ha : SquareSummable α) (hs : ∀ i, i ∉ R → α i = 0)
    (hp : 0 < power α) (hc : power α < C) (hh : 0 < h) :
    ‖raw R C α ha h - Fixed.packet α ha h‖ ^ 2 ≤
      (Fixed.success α ha h)⁻¹ * (Real.exp (-gap (power α) C / h) * 2) := by
  let y := Fixed.original (tilt α C) (tilt_sum ha C) h
  have hy : ‖y‖ = 1 := Fixed.unit _
  have hm := (((norm_sum vacuum.val).add (norm_sum y)).mul_left
    (Real.exp (-gap (power α) C / h))).mul_left (Fixed.success α ha h)⁻¹
  rw [Submodule.norm_coe, vacuum_unit, hy, one_pow, one_add_one_eq_two] at hm
  have hk := (inv_pos.mpr (Fixed.success_pos ha h)).le
  refine hasSum_le ?_ (norm_sum (raw R C α ha h - Fixed.packet α ha h).val) hm
  intro μ
  change ‖(raw R C α ha h).val μ - (Fixed.packet α ha h).val μ‖ ^ 2 ≤
    (Fixed.success α ha h)⁻¹ * (Real.exp (-gap (power α) C / h) *
      (‖vacuum.val μ‖ ^ 2 + ‖y μ‖ ^ 2))
  rw [raw_entry]
  split
  · rw [sub_self, norm_zero, zero_pow (by decide)]
    exact mul_nonneg hk (by positivity)
  · rename_i hμ
    rw [zero_sub, norm_neg]
    exact (packet_le ha h μ).trans
      (mul_le_mul_of_nonneg_left (discarded ha hs hp hc hh hμ) hk)

/-- The success probability of neutral projection costs only a
subexponential factor. A fixed positive exponent survives. -/
theorem raw_rate (ha : SquareSummable α) (hb : Balanced α) (hs : ∀ i, i ∉ R → α i = 0)
    (hp : 0 < power α) (hc : power α < C) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖raw R C α ha h - Fixed.packet α ha h‖ ^ 2 ≤
      Real.exp (-(gap (power α) C / 2) / h) := by
  have he := Fixed.exponential (show (0 : ℝ) < 2 by norm_num) (gap_pos hp hc)
    (Fixed.success_pos ha) (Fixed.subexponential ha hb)
  filter_upwards [self_mem_nhdsWithin, he] with h hh hu using
    (raw_distance ha hs hp hc hh).trans hu

theorem raw_close (ha : SquareSummable α) (hb : Balanced α) (hs : ∀ i, i ∉ R → α i = 0)
    (hp : 0 < power α) (hc : power α < C) :
    Tendsto (fun h => ‖raw R C α ha h - Fixed.packet α ha h‖) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => Real.exp (-(gap (power α) C / 2) / h))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (half_pos (gap_pos hp hc))))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [Real.sqrt_zero] using ht.sqrt)
  filter_upwards [raw_rate ha hb hs hp hc] with h he using Real.le_sqrt_of_sq_le he

#print axioms discarded
#print axioms raw_distance
#print axioms raw_rate
#print axioms raw_close
end ADM.Quantum.AntiWick.Infinite.Packet.Capped
