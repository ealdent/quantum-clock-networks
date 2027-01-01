import SliceZero
import SliceNoiseExact

/-! # An energy floor freezes a differentiable reading, also for unbounded generators -/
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

variable {b s : ℝ} {v : ℝ → Op E}

/-- If a single energy expectation is omitted at almost every time, any
differentiable Heisenberg observable commuting with its rate almost
everywhere is constant. No common domain or common spectral floor in time. -/
theorem stationary_of_missing (hab : a < b) (hu : ∀ s ∈ Icc a b, EvolvesAt U s)
    (hy : IsSelfAdjoint Y) (hi : ∀ s, U s * Z s = Y * U s)
    (hd : ∀ s ∈ Icc a b, HasDerivAt Z (v s) s)
    (hm : ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ e, ¬ Attains U s e)
    (hc : ∀ᵐ s ∂volume.restrict (Ioo a b), Commute (Z s) (v s))
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) : Z r = Z t := by
  apply fixed_ae hd _ hr ht
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hm, hc] with s hs hmiss hcomm
  have h := Ioo_subset_Icc_self hs
  obtain ⟨e,he⟩ := hmiss
  have hv := rate_selfAdjoint hab h (hd s h) (fun u hx => (hu u hx).hermitian hy hi)
  by_contra hn
  exact he ((hu s h).unrestricted hy hi (hd s h) hv hcomm hn e)

/-- The geometry can switch between countably many independently chosen
event fields, with no measurability requirement on which one is selected. -/
def AtlasFits (Z : ℝ → Op E) (a b : ℝ) : Prop :=
  ∃ (G : ℕ → Pair.Field E) (g : ℕ → ℝ → X → Block E),
    ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ i, Fits (G i) (g i) s (Z s)

omit [CompleteSpace E] in
theorem AtlasFits.single {G : Pair.Field E} {g : ℝ → X → Block E}
    (hz : ∀ᵐ s ∂volume.restrict (Ioo a b), Fits G g s (Z s)) :
    AtlasFits Z a b :=
  ⟨fun _ => G,fun _ => g,hz.mono fun _ h => ⟨0,h⟩⟩

theorem AtlasFits.commutes (hz : AtlasFits Z a b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt Z (v s) s) :
    ∀ᵐ s ∂volume.restrict (Ioo a b), Commute (Z s) (v s) := by
  obtain ⟨G,g,hg⟩ := hz
  have h := countable_iUnion (fun i => Fits.countable (G i) (g i) Z v)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hg,
    h.ae_notMem (volume.restrict (Ioo a b))] with s hs hfit hn
  obtain ⟨i,hi⟩ := hfit
  exact of_not_not fun hbad => hn (mem_iUnion.mpr ⟨i,hi,hd s (Ioo_subset_Icc_self hs),hbad⟩)

theorem AtlasFits.stationary (hz : AtlasFits Z a b)
    (hu : ∀ s ∈ Icc a b, EvolvesAt U s)
    (hy : IsSelfAdjoint Y) (hi : ∀ s, U s * Z s = Y * U s)
    (hd : ∀ s ∈ Icc a b, HasDerivAt Z (v s) s)
    (hm : ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ e, ¬ Attains U s e)
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) : Z r = Z t := by
  rcases (hr.1.trans hr.2).eq_or_lt with h|h
  · subst b
    simp only [Icc_self,mem_singleton_iff] at hr ht
    rw [hr,ht]
  exact stationary_of_missing h hu hy hi hd hm (hz.commutes hd) hr ht
#print axioms stationary_of_missing
#print axioms AtlasFits.single
#print axioms AtlasFits.commutes
#print axioms AtlasFits.stationary

end ADM.Slice
