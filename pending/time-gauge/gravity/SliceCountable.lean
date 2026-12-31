import SliceCut
import SliceSparseInterval

/-! # Countability of moving readings with spatially integrable metric realizations -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {f : Frame} {t s : ℝ}
  {F H : X → Op E} {Y : ℝ → Op E} {y : Op E} {b m : ℝ}

/-- A geometry can use a different embedding chart and a different
realizing smearing at every selected time. Only the event fields and the
physical trivialization have to be common. -/
structure Fits (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ) (y : Op E) : Prop where
  box : OnBox G g t
  graphs : ∃ f, GraphLaw f t G
  reads : Realized G g t y

variable [CompleteSpace E] {v : ℝ → Op E}

private theorem cut_cubic {K C u : ℝ} (hk : 0 ≤ K) (hu : |u| ≤ 1) (n : ℕ) :
    K * (2 * n * (C * |u|^3))^2 ≤ (2 * n * C)^2 * |u|^3 * K := by
  have h : (|u|^3)^2 ≤ |u|^3 := pow_le_of_le_one (by positivity)
    (pow_le_one₀ (abs_nonneg _) hu) (by decide)
  rw [← mul_assoc (2 * n : ℝ),mul_pow,mul_comm K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hk

/-- At most countably many times have a noncommuting derivative in
this class, with no measurability assumptions on the family of realizations. -/
theorem Fits.countable (G : Pair.Field E) (g : ℝ → X → Block E) (Y v : ℝ → Op E) :
    {t | Fits G g t (Y t) ∧ HasDerivAt Y (v t) t ∧ ¬Commute (Y t) (v t)}.Countable := by
  let U := {t | Fits G g t (Y t)}
  have ex : ∀ s ∈ U, ∃ L, Controlled (BasicRead G g s) (Y s) L :=
    fun _ h => h.reads
  choose! K hK using ex
  apply (Sparse.countable_cross_at U Y v K).mono
  rintro t ⟨ht,hd,hbad⟩
  refine ⟨ht,hd,?_⟩
  obtain ⟨f,hf⟩ := ht.graphs
  obtain ⟨C,hC,h⟩ := hf.cut_bound ht.box
  by_contra hk
  refine hbad (ht.reads.commutes ?_)
  intro F hl hi n
  have hc : Commute (cut F n) (Y t) := by
    have he := h t ht.box hl hi (hK t ht) n
    simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))
  by_contra hn
  refine hk ⟨cut F n,hc,⟨(2 * n * C)^2,?_⟩,hn⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t zero_lt_one)] with s hs hu
  have hs' : Fits G g s (Y s) := hs
  rw [Metric.mem_ball,Real.dist_eq] at hu
  exact (h s hs'.box hl hi (hK s hs) n).trans (cut_cubic (hK s hs).nonneg hu.le n)
#print axioms Fits.countable

end ADM.Slice
