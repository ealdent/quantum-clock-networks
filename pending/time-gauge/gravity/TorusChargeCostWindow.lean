import TorusChargeCostLower
import TorusChargeCostCenters

/-! # Conditioning a localized packet by occupation windows -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


open Capped

theorem nonzero_ae (ψ : ℝ → ↥neutral) :
    ∀ᶠ p in occupationLaw ψ, (ψ p.1).val p.2 ≠ 0 := by
  rw [eventually_probability]
  intro η hη
  refine Eventually.of_forall fun h F hf => ?_
  rw [Finset.sum_eq_zero]
  · exact hη.le
  exact fun μ hμ => by simp [not_not.mp (hf μ hμ)]

/-- Hard projection onto an event of probability tending to one has vanishing cost.
No independence between occupations or uniform cardinality estimate is used. -/
theorem near (E : ℝ → Finset AllOcc)
    (he : ∀ᶠ p in occupationLaw ψ, p.2 ∈ E p.1) :
    Tendsto (fun h => ‖cut (E h) (ψ h) - ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_probability.mp he _ (half_pos (pow_pos hε 2))] with h hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine lt_of_le_of_lt ?_ (half_lt_self (pow_pos hε 2))
  refine le_of_tendsto' (Capped.norm_sum (cut (E h) (ψ h) - ψ h).val) fun F => ?_
  refine le_trans ?_ (hh (F.filter (fun μ => μ ∉ E h)) fun _ hm => (Finset.mem_filter.mp hm).2)
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro μ _
  change ‖project (E h) (ψ h).val μ - (ψ h).val μ‖^2 ≤ _
  rw [project_coeff]
  by_cases hm : μ ∈ E h <;> simp [hm]

theorem selected {x : ↥neutral} {E : Finset AllOcc} {μ : AllOcc}
    (h : (normalize (cut E x)).val μ ≠ 0) : μ ∈ E ∧ x.val μ ≠ 0 := by
  change (‖cut E x‖ : ℂ)⁻¹ • (project E x.val μ) ≠ 0 at h
  rw [project_coeff] at h
  split at h
  · rename_i he
    exact ⟨he,fun hz => h (by rw [hz,smul_zero])⟩
  exact (h (smul_zero _)).elim

theorem slice_eq (F : Finset AllMode) (w : AllMode → ℝ) (p : ℝ × AllOcc)
    (h : ∀ i ∈ p.2, i ∈ F) : slice F w p = budget w p := by
  rw [slice,budget_eq]
  symm
  refine Finset.sum_subset (fun i hi => h i (Multiset.mem_toFinset.mp hi)) fun i _ hi => ?_
  simp [Multiset.count_eq_zero_of_notMem (show i ∉ p.2 from
    fun hi' => hi (Multiset.mem_toFinset.mpr hi'))]

theorem fits (hb : Center α β) (hp : Localized β ψ) (R : Finset AllMode)
    (hs : ∀ i, i ∈ R ↔ β i ≠ 0)
    (hm : ∀ h μ, (ψ h).val μ ≠ 0 → ∀ i ∈ μ, i ∈ R) :
    ∀ᶠ p in occupationLaw ψ, budget freq p ≤ minimum α := by
  have ht : first β = ∑ i ∈ R, ‖β i‖^2 * freq i :=
    (finite_sum (R:=R) (fun i hi => not_not.mp (mt (hs i).mpr hi)) freq).tsum_eq
  have he : ∀ᶠ p in occupationLaw ψ, slice R freq p = budget freq p :=
    (nonzero_ae ψ).mono fun p h => slice_eq R freq p (hm _ _ h)
  rcases hb.below with hl|⟨hl,hz⟩
  · rw [ht] at hl
    filter_upwards [he,(slice_limit hp R freq).eventually (gt_mem_nhds hl)] with p he' hu
    exact he'.symm.trans_le (le_of_lt hu)
  have hw (i : AllMode) (hi : i ∈ R) : freq i = 0 := by
    have hl' := Finset.single_le_sum (f:=fun i => ‖β i‖^2 * freq i)
      (fun i _ => mul_nonneg (sq_nonneg _) (freq_nonneg i)) hi
    rw [← ht,hl] at hl'
    exact le_antisymm (nonpos_of_mul_nonpos_right hl'
      (pow_pos (norm_pos_iff.mpr ((hs i).mp hi)) _)) (freq_nonneg i)
  filter_upwards [he] with p he'
  rw [← he',slice,hz,Finset.sum_eq_zero (fun i hi => by rw [hw i hi,mul_zero])]

#print axioms near
#print axioms fits

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
