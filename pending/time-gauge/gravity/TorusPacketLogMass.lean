import TorusPacketMass

/-! # No exponential cost in the projection probability at a fixed rational center -/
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

def probability (z : Mode S → ℂ) (h : ℝ) : ℝ := ‖Ray.onto (source z h)‖^2

theorem probability_le (z : Mode S → ℂ) (h : ℝ) : probability z h ≤ 1 := by
  have hx := (neutral.norm_orthogonalProjection_apply_le (source z h)).trans
    (source_unit z h).le
  exact pow_le_one₀ (norm_nonneg _) hx

variable {z : Mode S → ℂ}

theorem polynomial (hz : Admissible z) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      h ^ Fintype.card (Mode S) ≤ C * probability z h := by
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
  calc
    _ ≤ h^d * (price μ * Ray.penalty S (rounds q h) * probability z h) :=
      le_mul_of_one_le_right (by positivity) (mass hq hμ hm hh)
    _ = price μ * (h^d * Ray.penalty S (rounds q h)) * probability z h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (price_pos μ).le) (sq_nonneg _)

theorem subexponential (hz : Admissible z) :
    Tendsto (fun h : ℝ => h * Real.log (probability z h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := polynomial hz
  let d := Fintype.card (Mode S)
  have ht : Tendsto (fun h : ℝ => h * Real.log h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have he : Tendsto (fun h : ℝ => d * (h * Real.log h) - h * Real.log C)
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul,sub_zero] using
      (ht.const_mul (d:ℝ)).sub (hi.mul_const (Real.log C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hx' := hx.1
    have hpos := pow_pos hx' d
    have hp : 0 < probability z x := pos_of_mul_pos_right
      (hpos.trans_le (h x hx.1 hx.2)) hC.le
    have hu := Real.log_le_log hpos (h x hx.1 hx.2)
    rw [Real.log_mul hC.ne' hp.ne',Real.log_pow] at hu
    nlinarith [mul_le_mul_of_nonneg_left hu hx'.le]
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_nonpos_of_nonneg_of_nonpos (show 0 < x from hx).le
    (Real.log_nonpos (sq_nonneg _) (probability_le z x))

#print axioms polynomial
#print axioms subexponential

end ADM.Quantum.AntiWick.Infinite.Packet
