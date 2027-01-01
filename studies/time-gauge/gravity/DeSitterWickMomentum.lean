import DeSitterWickSteps

/-! # Every signed monomial preserves the physical translation constraint -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

variable (e : Catalog) (g : Triad) (q : Bool) (j : Signs) (w : Pattern)

theorem weight_change (h : ladder e g q j w ≠ 0) (k : ℕ) :
    weight (target e g q j w) k = weight w k + sign q * weight (g.pattern e) k := by
  obtain ⟨hi,hj,hl⟩ := (live e g q j w).mp h
  change charge (target e g q j w k) = charge (w k) + sign q * charge (g.pattern e k)
  by_cases hk : k ∈ g.active e
  · simp only [Triad.active,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rw [target_i,g.pattern_i,gain_charge hi]; simp [charge]
    · rw [target_j,g.pattern_j,gain_charge hj]; simp [charge]
    · rw [target_l,g.pattern_l,gain_charge hl]; simp [charge]
  rw [target_away _ _ _ _ _ hk,g.pattern_at,if_neg hk]
  simp [charge]

theorem momentum_extend (s : Finset ℕ) (hs : w.support ⊆ s) (i : I) :
    momentum e w i = ∑ k ∈ s, weight w k * (e k).1.val i := by
  refine Finset.sum_subset hs fun k _ hk => ?_
  simp [weight,Finsupp.notMem_support_iff.mp hk]

theorem momentum_target (h : ladder e g q j w ≠ 0) :
    momentum e (target e g q j w) = momentum e w := by
  let s := w.support ∪ (g.pattern e).support ∪ (target e g q j w).support
  have h₀ : w.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have h₁ : (g.pattern e).support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have h₂ : (target e g q j w).support ⊆ s := Finset.subset_union_right
  funext i
  rw [momentum_extend e _ s h₂ i]
  simp only [weight_change e g q j w h,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← momentum_extend _ _ s h₀,← momentum_extend _ _ s h₁,g.balanced,Pi.zero_apply,mul_zero,
    add_zero]

theorem target_injective :
    Function.Injective (fun u : {g : Ordered e // ladder e g.val q j w ≠ 0} =>
      target e u.val.val q j w) := by
  intro a b he
  change target e a.val.val q j w = target e b.val.val q j w at he
  apply Subtype.ext
  apply EinsteinVertex.Collinear.support_injective e
  have t : a.val.val.active e = b.val.val.active e := by
    ext k
    rw [active_iff _ _ _ _ _ a.property,active_iff _ _ _ _ _ b.property,he]
  change a.val.val.support = b.val.val.support
  rw [← Triad.pattern_sites _ e,← Triad.pattern_sites _ e,Triad.pattern_support,
    Triad.pattern_support,t]

abbrev allUp : Signs := (true,true,true)

theorem ladder_zero (h : j ≠ allUp) : ladder e g q j 0 = 0 := by
  rcases j with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> cases q <;> simp [ladder,root,count,allUp] at h ⊢

theorem ladder_vacuum : ladder e g q allUp 0 = 1 := by
  cases q <;> simp [ladder,root,count]

theorem target_vacuum : target e g true allUp 0 = g.pattern e := by
  ext i : 1
  by_cases h : i ∈ g.active e
  · simp only [Triad.active,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · rw [target_i,g.pattern_i]; rfl
    · rw [target_j,g.pattern_j]; rfl
    · rw [target_l,g.pattern_l]; rfl
  rw [target_away _ _ _ _ _ h,g.pattern_at,if_neg h]; rfl

theorem target_vacuum_neg : target e g false allUp 0 = g.reverse e := by
  ext i : 1
  rw [g.reverse_at,← target_vacuum]
  by_cases h : i ∈ g.active e
  · simp only [Triad.active,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · rw [target_i,target_i]; rfl
    · rw [target_j,target_j]; rfl
    · rw [target_l,target_l]; rfl
  rw [target_away _ _ _ _ _ h,target_away _ _ _ _ _ h]; rfl

#print axioms momentum_target
#print axioms target_injective
#print axioms target_vacuum
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
