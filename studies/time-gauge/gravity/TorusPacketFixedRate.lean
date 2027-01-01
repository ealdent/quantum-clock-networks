import TorusPacketFixedMass

/-! # The exact projection cost at every balanced square-summable center -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Fixed
variable {α : Labels}

theorem comparison (ha : SquareSummable α) {z : Mode S → ℂ} (hz : Admissible z)
    (hd : ∀ i, ‖z i‖^2 ≤ ‖α (embed S i)‖^2) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      h ^ Fintype.card (Mode S) ≤
        C * (Real.exp ((power α - ∑ i, ‖z i‖^2)/h) * success α ha h) := by
  obtain ⟨q,hq,μ,hμ,hm⟩ := hz
  let d := Fintype.card (Mode S)
  refine ⟨price μ * 8 ^ d,mul_pos (price_pos μ) (by positivity),?_⟩
  intro h hh h1
  have he : h * (4 * ((rounds q h : ℝ)+1)) ≤ 8 := by
    have hu := mul_le_mul_of_nonneg_left (rounds_bound hq hh) hh.le
    rw [mul_inv_cancel₀ hh.ne'] at hu
    linarith
  have hp : h^d * Ray.penalty S (rounds q h) ≤ 8^d := by
    unfold Ray.penalty
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) he _
  have hn := compare ha hd hh (neutral_copies hμ (rounds q h))
  have ht := (weight_bound hq hm hh).trans (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (price_pos _).le (Ray.penalty_nonneg _ _)))
  let qh := Real.exp ((power α - ∑ i, ‖z i‖^2)/h) * success α ha h
  calc
    _ ≤ h^d * (price μ * Ray.penalty S (rounds q h) * qh) :=
      le_mul_of_one_le_right (by positivity) ht
    _ = price μ * (h^d * Ray.penalty S (rounds q h)) * qh := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (price_pos μ).le)
      (mul_nonneg (Real.exp_pos _).le (success_pos ha h).le)

/-- The projected coherent state retains subexponential probability even
when the unpaired first and second charge moments diverge. -/
theorem subexponential (ha : SquareSummable α) (hb : Balanced α) :
    Tendsto (fun h => h * Real.log (success α ha h)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S,z,hz,hd,hl⟩ := hb.dominated ha
    (show power α - ε/2 < power α from sub_lt_self _ (half_pos hε))
  obtain ⟨C,hC,hc⟩ := comparison ha hz hd
  let d := Fintype.card (Mode S)
  have ht : Tendsto (fun h : ℝ => h * Real.log h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have he : Tendsto (fun h : ℝ => d * (h * Real.log h) - h * Real.log C)
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul,sub_zero] using
      (ht.const_mul (d:ℝ)).sub (hi.mul_const (Real.log C))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    he.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hε)))] with h hh hu
  have hx := hh.1
  have hlo := Real.log_le_log (pow_pos hx d) (hc h hx hh.2)
  rw [Real.log_mul hC.ne' (mul_pos (Real.exp_pos _) (success_pos ha h)).ne',
    Real.log_mul (Real.exp_pos _).ne' (success_pos ha h).ne',Real.log_exp,Real.log_pow] at hlo
  have hk := mul_le_mul_of_nonneg_left hlo hx.le
  rw [mul_add h (Real.log C),mul_add h,mul_div_cancel₀ _ hx.ne'] at hk
  have hm := mul_nonpos_of_nonneg_of_nonpos hx.le
    (Real.log_nonpos (success_pos ha h).le (success_le ha h))
  rw [Real.dist_eq,sub_zero,abs_of_nonpos hm]
  change -(ε/2) < (d:ℝ) * (h * Real.log h) - h * Real.log C at hu
  change h * ((d:ℝ) * Real.log h) ≤ _ at hk
  linarith

#print axioms comparison
#print axioms subexponential

end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
