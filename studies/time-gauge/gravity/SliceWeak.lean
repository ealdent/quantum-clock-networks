import SliceWeakNet

/-! # Countability and almost-everywhere commutation for WOT rates -/
noncomputable section
namespace ADM.Slice
open Set Filter Pair
open scoped Topology InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {t : ℝ} {Y : ℝ → Op E} {V : Op E}
open MeasureTheory
variable [CompleteSpace E]

/-- The exceptional set is chosen without choosing a derivative.
In particular no velocity, measurable or otherwise, is required away
from the points where a weak derivative is available. -/
theorem Fits.weak_exceptions (G : Pair.Field E) (g : ℝ → X → Block E) (Y : ℝ → Op E) :
    {t | Fits G g t (Y t) ∧ ∃ V, WeakRate Y V t ∧ ¬Commute (Y t) V}.Countable := by
  let U := {t | Fits G g t (Y t)}
  have ex : ∀ s ∈ U, ∃ L, Controlled (BasicRead G g s) (Y s) L :=
    fun _ h => h.reads
  choose! K hK using ex
  let S (n : ℕ) := {s ∈ U | K s ≤ (n : ℝ)}
  have hi : ∀ n : ℕ, {t ∈ S n | 𝓝[S n ∩ Ioi t] t = ⊥}.Countable :=
    fun _ => countable_setOf_isolated_right_within
  refine (countable_iUnion hi).mono ?_
  rintro t ⟨ht,V,hd,hbad⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (K t)
  refine mem_iUnion.mpr ⟨m,⟨ht,hm.le⟩,?_⟩
  by_contra hn
  let l := 𝓝[S m ∩ Ioi t] t
  haveI : l.NeBot := ⟨hn⟩
  have hl : l ≤ 𝓝[≠] t := nhdsWithin_mono _ fun s hs => (show t < s from hs.2).ne'
  obtain ⟨f,hf⟩ := ht.graphs
  obtain ⟨C,_,h⟩ := hf.cut_bound ht.box
  apply hbad
  apply ht.reads.commutes
  intro F hF hiF n
  have hc : Commute (cut F n) (Y t) := by
    have he := h t ht.box hF hiF (hK t ht) n
    simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))
  apply hd.commute_of_net (C := m * (2*n*C)^2) hl hc
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : Fits G g s (Y s) := hs.1.1
  refine (h s hs'.box hF hiF (hK s hs.1.1) n).trans ?_
  apply (mul_le_mul_of_nonneg_right hs.1.2 (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem Fits.countable_weak (G : Pair.Field E) (g : ℝ → X → Block E) (Y v : ℝ → Op E) :
    {t | Fits G g t (Y t) ∧ WeakRate Y (v t) t ∧ ¬Commute (Y t) (v t)}.Countable := by
  apply (Fits.weak_exceptions G g Y).mono
  intro t ht
  exact ⟨ht.1,v t,ht.2⟩

theorem Fits.countable_strong (G : Pair.Field E) (g : ℝ → X → Block E) (Y v : ℝ → Op E) :
    {t | Fits G g t (Y t) ∧ StrongRate Y (v t) t ∧ ¬Commute (Y t) (v t)}.Countable := by
  apply (Fits.countable_weak G g Y v).mono
  intro t ht
  exact ⟨ht.1,ht.2.1.weak,ht.2.2⟩

variable {G : Pair.Field E} {g : ℝ → X → Block E} {v : ℝ → Op E}
  {μ : Measure ℝ} [NoAtoms μ]

/-- Applies in particular to Lebesgue measure restricted to any window.
No continuity of the family of derivatives is used. -/
theorem Fits.weak_ae (hf : ∀ᵐ s ∂μ, Fits G g s (Y s))
    (hd : ∀ᵐ s ∂μ, WeakRate Y (v s) s) :
    ∀ᵐ s ∂μ, Commute (Y s) (v s) := by
  filter_upwards [hf,hd,(Fits.countable_weak G g Y v).ae_notMem μ] with s hs hy hn
  exact of_not_not fun h => hn ⟨hs,hy,h⟩

theorem Fits.strong_ae (hf : ∀ᵐ s ∂μ, Fits G g s (Y s))
    (hd : ∀ᵐ s ∂μ, StrongRate Y (v s) s) :
    ∀ᵐ s ∂μ, Commute (Y s) (v s) :=
  Fits.weak_ae (G:=G) (g:=g) hf (hd.mono fun _ he => he.weak)

#print axioms Fits.weak_exceptions
#print axioms Fits.countable_weak
#print axioms Fits.countable_strong
#print axioms Fits.weak_ae
#print axioms Fits.strong_ae
end ADM.Slice
