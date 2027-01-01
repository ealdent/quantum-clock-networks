import SliceBranchResolved

/-! # Uniform clock statistics for superpositions at two independent readings -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
variable {K : ℝ → End} {n : ℝ → ℕ} {x y : ℝ → ℝ → Sample.Hilbert}
  {f g : ℝ → ℝ} {D α δ : ℝ}

open Quantum.Osgood (UniformZero)

/-- The two input times may even differ. One Planck scale works for
all times, tolerances fixed, and all coherent amplitudes. -/
theorem separate (ha : ∀ h > 0, IsSelfAdjoint (K h)) (hc : ∀ h > 0, ‖K h‖ ≤ 1)
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hx : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖x h t‖ = 1)
    (hy : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖y h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) D (fun h t => ‖K h (x h t) - (f t : ℂ) • x h t‖))
    (hs : UniformZero (𝓝[>] 0) D (fun h t => ‖K h (y h t) - (g t : ℂ) • y h t‖))
    (hα : 0 < α) (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] 0, ∀ t s : ℝ, |t| ≤ D → |s| ≤ D →
      ∀ S T : Finset (Fin (n h+1)), Disjoint S T →
        (∀ k, |Sample.raw (n h) k - f t| < α → k ∈ S) →
        (∀ k, |Sample.raw (n h) k - g s| < α → k ∈ T) →
        ∀ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 →
        Resolved (K h) (n h) (x h t) (y h s)
          (normalized (a • x h t + b • y h s)) a b S T δ := by
  obtain ⟨ε,he⟩ := budget_exists hd
  filter_upwards [self_mem_nhdsWithin,capture ha hc hn hx hr hα he.1,
    capture ha hc hn hy hs hα he.1,avoid ha hc hn hx hr hα he.1,
    avoid ha hc hn hy hs hα he.1] with h hh hu hv hu' hv' t s ht hs' S T hst hS hT a b hw
  refine resolve (ha h hh) (hc h hh) (hx h hh t ht) (hy h hh s hs') hw he hst
    (hu t ht S hS) (hv s hs' T hT) (hv' s hs' S ?_) (hu' t ht T ?_)
    (hu' t ht _ ?_) (hv' s hs' _ ?_)
  · exact fun k hk h => Finset.disjoint_left.mp hst h (hT k hk)
  · exact fun k hk h => Finset.disjoint_left.mp hst (hS k hk) h
  · exact fun k hk h => Finset.mem_compl.mp h (Finset.mem_union_left _ (hS k hk))
  · exact fun k hk h => Finset.mem_compl.mp h (Finset.mem_union_right _ (hT k hk))
#print axioms separate

end Branch

end ADM.Slice
