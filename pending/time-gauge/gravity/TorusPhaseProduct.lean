import TorusPhaseBox

/-! # Decay of products of vanishing cell volumes under arbitrary exhaustion -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

theorem card_limit (K : Finset Site) :
    Tendsto (fun S : Finset Site => (S \ K).card) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  obtain ⟨A,hA⟩ := Infinite.exists_subset_card_eq Site (n+K.card)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop K] with S ha hk
  have h : A.card ≤ S.card := Finset.card_le_card ha
  rw [Finset.card_sdiff_of_subset hk]
  omega

theorem product_limit {f : Site → ℝ} (hn : ∀ i, 0 ≤ f i)
    (hf : Tendsto f cofinite (𝓝 0)) :
    Tendsto (fun S : Finset Site => ∏ i ∈ S, f i) atTop (𝓝 0) := by
  have e := eventually_cofinite.mp (hf.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  let K := e.toFinset
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (card_limit K)).mul_const (∏ i ∈ K, f i)
  rw [zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun S => Finset.prod_nonneg fun i _ => hn i) ?_
  filter_upwards [eventually_ge_atTop K] with S hS
  rw [← Finset.prod_sdiff (show K ⊆ S from hS),Function.comp_apply,← Finset.prod_const]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => hn i) ?_)
    (Finset.prod_nonneg fun i _ => hn i)
  intro i hi
  by_contra hi'
  exact (Finset.mem_sdiff.mp hi).2 (e.mem_toFinset.mpr hi')

#print axioms product_limit

end ADM.Quantum.TorusPhase
