import TorusChargeTightEstimate

/-! # Occupation convergence in probability for an arbitrary localized family -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {ψ : ℝ → ↥neutral}

namespace Charge

/-- A property of (h,μ) holds eventually when the occupation probability
of its failure tends to zero as h tends to zero from above. Finite sums
work even if a later observable has infinite mean. -/
def occupationLaw (ψ : ℝ → ↥neutral) : Filter (ℝ × AllOcc) where
  sets := {s | ∀ η > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E : Finset AllOcc,
    (∀ μ ∈ E, (h,μ) ∉ s) → ∑ μ ∈ E, ‖(ψ h).val μ‖^2 ≤ η}
  univ_sets := by
    intro η hη
    exact Eventually.of_forall fun h E he => by
      rw [Finset.eq_empty_of_forall_notMem fun μ hμ => he μ hμ (mem_univ _),
        Finset.sum_empty]
      exact hη.le
  sets_of_superset := by
    intro s t hs hst η hη
    filter_upwards [hs η hη] with h hh
    exact fun E he => hh E fun μ hμ hm => he μ hμ (hst hm)
  inter_sets := by
    classical
    intro s t hs ht η hη
    filter_upwards [hs (η/2) (half_pos hη),ht (η/2) (half_pos hη)] with h h₁ h₂
    intro E he
    rw [← Finset.sum_filter_add_sum_filter_not E (fun μ => (h,μ) ∈ s)]
    refine (add_le_add (h₂ _ ?_) (h₁ _ ?_)).trans_eq (add_halves η)
    · intro μ hμ hm
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hμ
      exact he μ hx ⟨hy,hm⟩
    · exact fun μ hμ => (Finset.mem_filter.mp hμ).2

theorem eventually_probability {P : ℝ × AllOcc → Prop} :
    (∀ᶠ p in occupationLaw ψ, P p) ↔
    ∀ η > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E : Finset AllOcc,
      (∀ μ ∈ E, ¬P (h,μ)) → ∑ μ ∈ E, ‖(ψ h).val μ‖^2 ≤ η := Iff.rfl

theorem parameter (ψ : ℝ → ↥neutral) :
    Tendsto Prod.fst (occupationLaw ψ) (𝓝[>] (0:ℝ)) := by
  intro U hu
  apply eventually_probability.mpr
  intro η hη
  filter_upwards [hu] with h hh
  intro E he
  rw [Finset.eq_empty_of_forall_notMem fun μ hμ => he μ hμ hh,Finset.sum_empty]
  exact hη.le

theorem positive (ψ : ℝ → ↥neutral) : ∀ᶠ p in occupationLaw ψ, 0 < p.1 :=
  (parameter ψ).eventually self_mem_nhdsWithin

theorem neutral_ae (ψ : ℝ → ↥neutral) : ∀ᶠ p in occupationLaw ψ, momentum p.2 = 0 := by
  rw [eventually_probability]
  intro η hη
  refine Eventually.of_forall fun h E he => ?_
  rw [Finset.sum_eq_zero]
  · exact hη.le
  intro μ hμ
  rw [(mem_neutral _).mp (ψ h).property μ (he μ hμ),norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem probability_neBot (hu : ∀ h > 0, ‖ψ h‖ = 1) : NeBot (occupationLaw ψ) := by
  rw [neBot_iff,ne_eq,← eventually_false_iff_eq_bot,eventually_probability]
  intro hf
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,he⟩ := (ht.and (hf (1/2) (by norm_num))).exists
  have hx : ‖(ψ h).val‖^2 ≤ 1/2 :=
    le_of_tendsto' (Occupation.fock_mass (ψ h).val) fun E => he E fun _ _ => id
  rw [Submodule.norm_coe,hu h hh,one_pow] at hx
  norm_num at hx

end Charge

open Charge

theorem Localized.occupation_radius (hp : Localized α ψ) (i : AllMode) :
    Tendsto (fun p : ℝ × AllOcc => Charge.radius p.1 i p.2) (occupationLaw ψ) (𝓝 ‖α i‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := ε/2
  have hr : 0 < r := half_pos hε
  let U : Set Labels := {z | |‖z i‖ - ‖α i‖| < r}
  have hu : U ∈ 𝓝 α := by
    have hc : Continuous (fun z : Labels => |‖z i‖ - ‖α i‖|) :=
      ((continuous_apply i).norm.sub continuous_const).abs
    exact hc.continuousAt.preimage_mem_nhds (gt_mem_nhds
      (show |‖α i‖ - ‖α i‖| < r by simpa using hr))
  rw [eventually_probability]
  intro η hη
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos (sq_pos_of_pos hr))),hp.control U hu _ (half_pos hη)] with h hh hb hc
  change 0 < h at hh
  change h < r^2/2 at hb
  have hm := hc _ (miss_measurable h i ‖α i‖ r) (miss_bound h i ‖α i‖ r)
    (fun j => miss_invariant _ _ _ _ (component j)) (miss_nonneg _ _ _ _) (by
      intro z hz
      change |‖(Real.sqrt h • z) i‖ - ‖α i‖| < r at hz
      rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hz
      exact if_neg (not_le.mpr hz))
  intro E he
  have hlim := occupation_miss (a:=‖α i‖) (i:=i) hh.le hr (ψ h).val E (by
    intro μ hμ
    rw [show 2*r = ε by dsimp [r]; ring]
    simpa only [Real.dist_eq,not_lt] using he μ hμ)
  apply le_of_mul_le_mul_left _ (show 0 < r^2 - h by linarith)
  exact (hlim.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hη.le])

/-- Convergence in probability of the scaled count in every fixed mode.
No bound on occupation moments is used. -/
theorem Localized.occupation_limit (hp : Localized α ψ) (i : AllMode) :
    Tendsto (fun p : ℝ × AllOcc => p.1 * (p.2.count i : ℝ)) (occupationLaw ψ) (𝓝 (‖α i‖^2)) := by
  have ht := ((hp.occupation_radius i).pow 2).sub
    ((parameter ψ).mono_right nhdsWithin_le_nhds)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [positive ψ] with p hh
  rw [Charge.radius,Real.sq_sqrt (by positivity)]
  ring

#print axioms Charge.probability_neBot
#print axioms Localized.occupation_radius
#print axioms Localized.occupation_limit

end ADM.Quantum.AntiWick.Infinite.Packet
