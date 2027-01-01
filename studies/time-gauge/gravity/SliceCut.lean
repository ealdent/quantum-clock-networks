import SliceBackCone
import SliceGenerated
import SliceTruncate

/-! # A fixed bounded test against spatially integrable metric data -/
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

theorem Realized.add {z : Op E} (hy : Realized G g t y) (hz : Realized G g t z) :
    Realized G g t (y + z) := by
  obtain ⟨_,h⟩ := hy
  obtain ⟨_,k⟩ := hz
  exact ⟨_,h.add k⟩

theorem Realized.mul {z : Op E} (hy : Realized G g t y) (hz : Realized G g t z) :
    Realized G g t (y * z) := by
  obtain ⟨_,h⟩ := hy
  obtain ⟨_,k⟩ := hz
  exact ⟨_,h.mul k⟩

theorem Realized.ratio {N D V : Op E} (hn : Realized G g t N) (hd : Realized G g t D)
    (he : D * y = N) (hi : V * D = 1) : Realized G g t y := by
  obtain ⟨_,h⟩ := hn
  obtain ⟨_,k⟩ := hd
  exact ⟨_,h.ratio k he hi⟩

variable [CompleteSpace E]
attribute [local instance] cell_finite

def cut (F : X → Op E) (n : ℕ) := ∫ x, boundedPart F n x ∂cell

omit [CompleteSpace E] in
theorem Realized.commutes {B : Op E} (hy : Realized G g t y)
    (hc : ∀ F, LocalRead (jointReads G g) t F → Integrable F cell →
      ∀ n, Commute (cut F n) B) : Commute y B := by
  obtain ⟨_,k⟩ := hy
  apply k.central
  rintro _ _ ⟨F,hF,hi,rfl,rfl⟩
  exact commute_of_boundedPart hi (hc F hF hi)

/-- The first test is fixed before varying s. The integral on the
second slice need have only a finite first absolute moment. -/
theorem GraphLaw.cut_bound (c : GraphLaw f t G) (ht : OnBox G g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, OnBox G g s → ∀ {F : X → Op E},
      LocalRead (jointReads G g) t F → Integrable F cell →
      ∀ {z L}, Controlled (BasicRead G g s) z L → ∀ n : ℕ,
        defect (cut F n) z ≤ L * (2 * n * (C * |s - t|^3))^2 := by
  obtain ⟨C,hC,hc⟩ := c.reverse ht
  refine ⟨C,hC,?_⟩
  intro s hs F hF hi z L hz n
  rw [defect_swap]
  refine hz.estimate _ _ (sq_nonneg _) ?_
  rintro _ _ ⟨H,hH,hj,rfl,rfl⟩
  rw [defect_swap,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hc s hs hF hH).truncate hi hj n) 2
#print axioms Realized.add
#print axioms Realized.mul
#print axioms Realized.ratio
#print axioms Realized.commutes
#print axioms GraphLaw.cut_bound

end ADM.Slice
