import GowdyArealHardyDefect

/-! # A finite-band positive-energy witness

The constant packet on 0 < k < 1 has unit norm for any unit fibre value.
The translated comparison vector is then supported entirely on the
negative half-line and the one-quarter lower bound has no tail error. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E]

def packet (v : E) : Kin E := indicatorConstLp 2
  (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) (by rw [Real.volume_Ioo]; finiteness) v

theorem packet_ae (v : E) :
    ⇑(packet v) =ᵐ[volume] (Ioo (0:ℝ) 1).indicator (fun _ => v) :=
  indicatorConstLp_coeFn

theorem packet_positive (v : E) : Positive (packet v) := by
  filter_upwards [packet_ae v] with k hk
  intro h
  rw [hk,indicator_of_notMem (show k ∉ Ioo (0:ℝ) 1 from fun g => not_lt.mpr h g.1)]

theorem packet_norm (v : E) : ‖packet v‖ = ‖v‖ := by
  rw [packet,norm_indicatorConstLp (by norm_num) (by norm_num),
    Real.volume_real_Ioo_of_le zero_le_one,sub_zero,Real.one_rpow,mul_one]

variable [InnerProductSpace ℂ E]

theorem packet_tail (v : E) : event (lastEvent 1) (packet v) = 0 := by
  apply Lp.ext
  filter_upwards [event_ae (lastEvent 1) (packet v),packet_ae v,
    Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k he hk hz
  rw [he,hz,Pi.zero_apply]
  by_cases h : k ∈ Ioo (0:ℝ) 1
  · have hs : k ∉ {p : ℝ | 1 ≤ |p|} := not_le.mpr ((abs_of_pos h.1).trans_lt h.2)
    rw [indicator_of_notMem hs]
  by_cases hs : k ∈ {p : ℝ | 1 ≤ |p|}
  · rw [indicator_of_mem hs,hk,indicator_of_notMem h]
  rw [indicator_of_notMem hs]

theorem unit_value [Nontrivial E] : ∃ v : E, ‖v‖ = 1 := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  refine ⟨(‖v‖ : ℂ)⁻¹ • v,?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem positive_unit [Nontrivial E] : ∃ x : Kin E, Positive x ∧ ‖x‖ = 1 := by
  obtain ⟨v,hv⟩ := unit_value (E := E)
  exact ⟨packet v,packet_positive v,(packet_norm v).trans hv⟩

variable [CompleteSpace E]

theorem packet_leakage {v : E} (hv : ‖v‖ = 1) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), 1/4 ≤ ‖neg (read hS (packet v))‖ := by
  obtain ⟨S,hS,h⟩ := leakage_tail ((packet_norm v).trans hv) 1
  rw [packet_tail,norm_zero,zero_add] at h
  exact ⟨S,hS,h⟩

theorem packet_defect {v : E} (hv : ‖v‖ = 1) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S),
      1/16 ≤ (⟪packet v,compress hS (packet v) -
        compress hS (compress hS (packet v))⟫_ℂ).re := by
  obtain ⟨S,hS,h⟩ := packet_leakage hv
  refine ⟨S,hS,?_⟩
  rw [compress_defect hS (packet_positive v)]
  nlinarith

#print axioms packet
#print axioms packet_ae
#print axioms packet_positive
#print axioms packet_norm
#print axioms packet_tail
#print axioms unit_value
#print axioms positive_unit
#print axioms packet_leakage
#print axioms packet_defect

end ADM.Gowdy.ArealHardy
