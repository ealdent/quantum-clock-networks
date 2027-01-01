import SliceWeakFixed

/-! # Stationarity without a continuous derivative or a common Hamiltonian -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

variable {b : ℝ}

/-- No derivative is requested at singular readings. The form assumption
on a dense set of transported states prevents changes concentrated on
a null set of times. -/
theorem AtlasFits.weak_stationary (hz : AtlasFits Z a b) (ho : Orbit U Y Z)
    (hD : Common U a b)
    (hk : ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ K : Hamiltonian E, K.At U s)
    (hv : ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ V, WeakRate Z V s)
    (hm : ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ e, ¬ Attains U s e)
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) : Z r = Z t := by
  apply ho.fixed hD _ hr ht
  obtain ⟨G,g,hg⟩ := hz
  have h := countable_iUnion (fun i => ho.exceptional (G i) (g i))
  filter_upwards [hg,hk,hv,hm,h.ae_notMem (volume.restrict (Ioo a b))]
    with s hs hks hvs hms hn
  obtain ⟨i,hi⟩ := hs
  obtain ⟨V,hV⟩ := hvs
  have he : V = 0 := by
    by_contra hb
    exact hn (mem_iUnion.mpr ⟨i,hi,hks,hms,V,hb,hV⟩)
  rwa [he] at hV

/-- A single Hamiltonian domain is enough. -/
theorem Hamiltonian.common {K : Hamiltonian E} (hk : ∀ s ∈ Icc a b, K.At U s) :
    Common U a b := by
  refine K.dense.mono ?_
  intro x hx s hs
  exact (hk s hs ⟨x,hx⟩).differentiableAt
#print axioms AtlasFits.weak_stationary
#print axioms Hamiltonian.common

end ADM.Slice
