import GowdyArealEnergyEncode

/-! # Inverting the two energy channels

Off-diagonal compositions vanish. The diagonal compositions are
projections onto the appropriate open half-lines. The origin contributes
no Lebesgue mass, so the two inverse channels reconstruct every input.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {m : ℝ}

theorem decode_encode_ae (σ : Bool) (hm : 0 < m) (x : Kin E) :
    ⇑(decode σ m (encode σ m x)) =ᵐ[volume] (side σ).indicator ⇑x := by
  filter_upwards [decode_ae σ hm (encode σ m x), energy_ae σ hm (encode_ae σ hm x)]
    with p hp hx
  rw [hp]
  by_cases h : p ∈ side σ
  · rw [indicator_of_mem h, indicator_of_mem h, hx h, if_pos (energy_pos hm (side_ne h)),
      rad_energy hm h, smul_smul, ← Complex.ofReal_mul, back_weight hm (side_ne h),
      Complex.ofReal_one, one_smul]
  rw [indicator_of_notMem h, indicator_of_notMem h]

theorem decode_encode_pair (hm : 0 < m) (x : Kin E) :
    decode true m (encode true m x) + decode false m (encode false m x) = x := by
  have hne : ∀ᵐ p : ℝ ∂volume, p ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (decode true m (encode true m x))
    (decode false m (encode false m x)), decode_encode_ae true hm x,
    decode_encode_ae false hm x, hne] with p hp ht hf hn
  rw [hp, Pi.add_apply, ht, hf]
  rcases lt_or_gt_of_ne hn with h | h
  · simp [side, sign, h, not_lt.mpr h.le]
  simp [side, sign, h, not_lt.mpr h.le]

theorem encode_decode_ae (σ : Bool) (hm : 0 < m) (y : Kin E) :
    ⇑(encode σ m (decode σ m y)) =ᵐ[volume] (Ioi 0).indicator ⇑y := by
  filter_upwards [encode_ae σ hm (decode σ m y), rad_ae σ hm (decode_ae σ hm y)]
    with k hk hy
  rw [hk]
  by_cases h : 0 < k
  · rw [if_pos h, indicator_of_mem (mem_Ioi.mpr h), hy h,
      indicator_of_mem (rad_side σ hm h), energy_rad σ hm h, smul_smul, ← Complex.ofReal_mul,
      weight_back σ hm h, Complex.ofReal_one, one_smul]
  rw [if_neg h, indicator_of_notMem (mt mem_Ioi.mp h)]

theorem encode_decode (σ : Bool) (hm : 0 < m) {y : Kin E} (hy : Positive y) :
    encode σ m (decode σ m y) = y := by
  apply Lp.ext
  filter_upwards [encode_decode_ae σ hm y, hy] with k hk h
  rw [hk]
  by_cases hp : 0 < k
  · rw [indicator_of_mem (mem_Ioi.mpr hp)]
  rw [indicator_of_notMem (mt mem_Ioi.mp hp), h (le_of_not_gt hp)]

theorem encode_decode_other (σ : Bool) (hm : 0 < m) (y : Kin E) :
    encode σ m (decode (!σ) m y) = 0 := by
  apply Lp.ext
  filter_upwards [encode_ae σ hm (decode (!σ) m y), rad_ae σ hm (decode_ae (!σ) hm y),
    Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hk hy hz
  rw [hk, hz, Pi.zero_apply]
  split
  · next h =>
      rw [hy h, indicator_of_notMem (side_exclusive (rad_side σ hm h)), smul_zero]
  rfl

theorem decode_norm (σ : Bool) (hm : 0 < m) {y : Kin E} (hy : Positive y) :
    ‖decode σ m y‖ = ‖y‖ := by
  refine le_antisymm (decode_bound σ m y) ?_
  have he := encode_bound σ m (decode σ m y)
  rwa [encode_decode σ hm hy] at he

theorem encode_decode_pair (hm : 0 < m) {y : Bool → Kin E} (hy : ∀ σ, Positive (y σ))
    (σ : Bool) : encode σ m (decode true m (y true) + decode false m (y false)) = y σ := by
  rw [map_add]
  cases σ
  · rw [encode_decode false hm (hy false)]
    exact (congrArg (· + y false) (encode_decode_other false hm (y true))).trans (zero_add _)
  rw [encode_decode true hm (hy true)]
  exact (congrArg (y true + ·) (encode_decode_other true hm (y false))).trans (add_zero _)

theorem range_iff (hm : 0 < m) (y : Bool → Kin E) :
    (∃ x : Kin E, ∀ σ, encode σ m x = y σ) ↔ ∀ σ, Positive (y σ) := by
  constructor
  · rintro ⟨x, h⟩ σ
    rw [← h]
    exact encode_positive σ hm x
  intro h
  exact ⟨_, encode_decode_pair hm h⟩

#print axioms decode_encode_ae
#print axioms decode_encode_pair
#print axioms encode_decode_ae
#print axioms encode_decode
#print axioms encode_decode_other
#print axioms decode_norm
#print axioms encode_decode_pair
#print axioms range_iff

end ADM.Gowdy.ArealEnergy
