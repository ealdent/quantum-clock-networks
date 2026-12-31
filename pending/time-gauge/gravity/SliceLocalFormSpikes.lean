import SliceLocalForm

/-! # Inverse-square growth can occur about only countably many finite readings -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open TopologicalSpace

/-- Times at which all other nearby allowed values exceed every bound.
No regularity of the real function or of S is assumed. -/
def spikes (f : ℝ → ℝ) (S : Set ℝ) : Set ℝ :=
  {r ∈ S | ∀ M : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] r, t ∈ S → M < f t}

theorem spikes_countable (f : ℝ → ℝ) (S : Set ℝ) : (spikes f S).Countable := by
  let D := fun n : ℕ => {r ∈ spikes f S | f r ≤ n}
  have hd (n : ℕ) : (D n).Countable := by
    have hiso (r : ℝ) (hr : r ∈ D n) : {r} ∈ 𝓝[D n] r := by
      obtain ⟨s,hs,hr',hu⟩ := mem_nhdsWithin.mp (hr.1.2 n)
      refine mem_nhdsWithin.mpr ⟨s,hs,hr',?_⟩
      intro t ht
      by_contra he
      exact (hu (show t ∈ s ∩ {r}ᶜ from ⟨ht.1,he⟩) ht.2.1.1).not_ge ht.2.2
    obtain ⟨Y,_,hY,hc⟩ :=
      countable_cover_nhdsWithin (s:=D n) (f:=fun r => {r}) hiso
    exact hY.mono (by simpa using hc)
  refine (countable_iUnion hd).mono (fun r hr => ?_)
  obtain ⟨n,hn⟩ := exists_nat_gt (f r)
  exact mem_iUnion.mpr ⟨n,hr,hn.le⟩
#print axioms spikes_countable

end LocalForm

end ADM.Slice
