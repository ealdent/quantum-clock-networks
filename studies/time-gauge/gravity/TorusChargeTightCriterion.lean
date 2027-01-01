import TorusChargeTightProbability

/-! # Exact criterion for absence of residual translation charge -/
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

/-- Single particle charge contributed by modes outside the section. -/
def omitted (S : Finset Site) (j : I) : AllMode → ℝ :=
  Sum.elim (fun _ => 0) fun a => if a.1 ∈ S then 0 else component j (.inr a)

/-- Scaled signed charge in the omitted wave modes. -/
def outside (S : Finset Site) (j : I) (p : ℝ × AllOcc) : ℝ :=
  p.1 * (p.2.map (omitted S j)).sum

/-- Unscaled signed occupation in the retained section. -/
def inside (S : Finset Site) (j : I) (μ : AllOcc) : ℝ :=
  ∑ a ∈ S, ((μ.count (.inr (a,true)) : ℝ) - (μ.count (.inr (a,false)) : ℝ)) *
    (a.1.val j : ℝ)

private theorem inside_cons (S : Finset Site) (j : I) (i : AllMode) (μ : AllOcc) :
    inside S j (i ::ₘ μ) = inside S j {i} + inside S j μ := by
  rw [inside,inside,inside,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Multiset.count_cons,Multiset.count_singleton,Nat.cast_add]
  ring

private theorem single (S : Finset Site) (j : I) (i : AllMode) :
    omitted S j i + inside S j {i} = component j i := by
  rcases i with g|⟨a,(_|_)⟩
  · simp [omitted,inside,component]
  all_goals
    by_cases ha : a ∈ S <;>
      simp [omitted,inside,component,Multiset.count_singleton,ha,ite_mul,neg_mul,
        Finset.sum_neg_distrib]

theorem partition (S : Finset Site) (j : I) (μ : AllOcc) :
    (μ.map (omitted S j)).sum + inside S j μ = momentum μ j := by
  induction μ using Multiset.induction_on with
  | empty => simp [inside,momentum]
  | cons i μ ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,inside_cons,add_add_add_comm,single,ih]
    simp only [momentum,Multiset.map_cons,Multiset.sum_cons]

end Charge

open Charge

/-- On every fixed section the omitted signed charge converges in probability
to minus the corresponding classical drift. -/
theorem Localized.outside_limit (hp : Localized α ψ) (S : Finset Site) (j : I) :
    Tendsto (outside S j) (occupationLaw ψ) (𝓝 (-drift α S j)) := by
  have ht : Tendsto (fun p : ℝ × AllOcc => p.1 * inside S j p.2)
      (occupationLaw ψ) (𝓝 (drift α S j)) := by
    rw [drift_eq]
    simp only [inside,Finset.mul_sum,← mul_assoc,mul_sub,paired]
    refine tendsto_finset_sum S fun a _ => ?_
    exact ((hp.occupation_limit (.inr (a,true))).sub
      (hp.occupation_limit (.inr (a,false)))).mul_const _
  refine ht.neg.congr' ?_
  filter_upwards [neutral_ae ψ] with p hn
  have he := Charge.partition S j p.2
  rw [hn,Pi.zero_apply] at he
  rw [outside,eq_neg_of_add_eq_zero_left he,mul_neg]

/-- Iterated charge tightness in probability. For any component and tolerance,
every sufficiently large finite section has vanishing probability of an
omitted charge of at least that size, in the small-h limit. -/
def ChargeTight (ψ : ℝ → ↥neutral) : Prop :=
  ∀ j : I, ∀ r > 0, ∀ᶠ S in (atTop : Filter (Finset Site)),
    ∀ᶠ p in occupationLaw ψ, |outside S j p| < r

/-- It already suffices for small omitted charges to have a probability
that does not tend to zero. The chosen subsequence can depend on the section. -/
theorem Localized.balanced_of_frequent (hp : Localized α ψ)
    (ht : ∀ j : I, ∀ r > 0, ∀ᶠ S in (atTop : Filter (Finset Site)),
      ∃ᶠ p in occupationLaw ψ, |outside S j p| ≤ r) : Balanced α := by
  intro j
  change Tendsto (fun S : Finset Site => ∑ a ∈ S, paired α j a) atTop (𝓝 0)
  simp_rw [← drift_eq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht j _ (half_pos hε)] with S hs
  have hl := le_of_tendsto_of_frequently (hp.outside_limit S j).abs hs
  rw [abs_neg] at hl
  rw [Real.dist_eq,sub_zero]
  exact hl.trans_lt (half_lt_self hε)

theorem Localized.balanced_of_charge_tight (hp : Localized α ψ)
    (ht : ChargeTight ψ) : Balanced α := by
  haveI := probability_neBot hp.unit
  refine hp.balanced_of_frequent fun j r hr => ?_
  filter_upwards [ht j r hr] with S hs
  exact (hs.mono fun _ h => h.le).frequently

theorem Localized.balanced_iff_charge_tight (hp : Localized α ψ) :
    Balanced α ↔ ChargeTight ψ := by
  refine ⟨fun hb j r hr => ?_,hp.balanced_of_charge_tight⟩
  have ht := (hb.drift_zero j).abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with S hs
  have he : |-drift α S j| < r := by rw [abs_neg]; exact hs
  exact (hp.outside_limit S j).abs.eventually (gt_mem_nhds he)

#print axioms Charge.partition
#print axioms Localized.outside_limit
#print axioms Localized.balanced_of_frequent
#print axioms Localized.balanced_of_charge_tight
#print axioms Localized.balanced_iff_charge_tight

end ADM.Quantum.AntiWick.Infinite.Packet
