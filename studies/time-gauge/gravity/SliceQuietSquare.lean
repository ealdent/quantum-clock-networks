import SliceCountable
import SliceQuietMeasure

/-! # Quadratically integrable spatial readings on an arbitrary set of slices -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
attribute [local instance] cell_finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ}
  {F : X → Op E} {Z : ℝ → Op E} {y D N V : Op E}

/-- The comparison uses an L² cost on the earlier *argument* of the
commutator bound, with no ordering restriction on the two instants. -/
def SquareRead (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ)
    (Y : Op E) (w : ℝ) :=
  ∃ F, LocalRead (jointReads G g) t F ∧ Integrable F cell ∧
    Integrable (fun x => ‖F x‖ ^ 2) cell ∧
    Y = (∫ x, F x ∂cell) ∧ w = (∫ x, ‖F x‖ ^ 2 ∂cell)

/-- No uniform bound or measurability in time is part of this condition. -/
structure SquareFits (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ) (y : Op E) : Prop
    extends Fits G g t y where
  square : ∃ L, Controlled (SquareRead G g t) y L

theorem SquareFits.mean (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (hF : LocalRead (jointReads G g) t F) (hi : Integrable F cell)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2) cell) :
    SquareFits G g t (∫ x, F x ∂cell) :=
  ⟨⟨hb,hg,Realized.mean hF hi⟩,_,Controlled.atom (R:=SquareRead G g t)
    ⟨F,hF,hi,h₂,rfl,rfl⟩ (integral_nonneg fun _ => sq_nonneg _)⟩

theorem SquareFits.ratio (hn : SquareFits G g t N) (hd : SquareFits G g t D)
    (e : D * y = N) (hi : V * D = 1) : SquareFits G g t y := by
  obtain ⟨_,h₁⟩ := hn.reads
  obtain ⟨_,h₂⟩ := hd.reads
  obtain ⟨_,h₃⟩ := hn.square
  obtain ⟨_,h₄⟩ := hd.square
  exact ⟨⟨hn.box,hn.graphs,_,h₁.ratio h₂ e hi⟩,_,h₃.ratio h₄ e hi⟩

variable [CompleteSpace E]

/-- A single comparison cost at the fixed slice controls its commutator
with every ordinary L¹ reading on a second slice. -/
theorem SquareFits.bound (h : SquareFits G g t y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℝ} {z : Op E} {L : ℝ}, OnBox G g s →
      Controlled (BasicRead G g s) z L → defect y z ≤ K * |s-t|^3 * L := by
  obtain ⟨f,hf⟩ := h.graphs
  obtain ⟨C,hC,hc⟩ := hf.reverse h.box
  obtain ⟨k,hk⟩ := h.square
  refine ⟨k*(4*C),mul_nonneg hk.nonneg (by positivity),?_⟩
  intro s z L hs hl
  rw [mul_assoc k (4*C)]
  refine hk.cross hl (by positivity) ?_ ?_
  · rintro _ _ ⟨F,_,_,_,rfl,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
  · rintro _ _ ⟨F,hF,hi,h₂,rfl,rfl⟩ _ _ ⟨H,hH,hj,rfl,rfl⟩
    rw [defect_swap]
    exact ((hc s hs hF hH).bound_sq (by positivity) hj hi h₂).trans_eq (by ring)

/-- Extract a common cubic bound on a set of positive outer measure. -/
theorem SquareFits.controlled_part {A : Set ℝ} (hA : 0 < volume A)
    (hf : ∀ t ∈ A, SquareFits G g t (Z t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ S ⊆ A, 0 < volume S ∧
      ∀ t ∈ S, ∀ s ∈ S, defect (Z t) (Z s) ≤ C * |s-t|^3 := by
  have ex : ∀ s ∈ A, ∃ L, Controlled (BasicRead G g s) (Z s) L :=
    fun s hs => (hf s hs).reads
  choose! L hl using ex
  choose! K hk0 hk using fun t ht => (hf t ht).bound
  obtain ⟨S,hsub,hs,n,hn⟩ := QuietSets.bounded_part hA K L
  refine ⟨(n:ℝ)^2,sq_nonneg _,S,hsub,hs,?_⟩
  intro t ht s hs'
  refine (hk t (hsub ht) (hf s (hsub hs')).box (hl s (hsub hs'))).trans ?_
  calc
    _ ≤ (n:ℝ) * |s-t|^3 * n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hn t ht).1 (by positivity)) (hn s hs').2
        (hl s (hsub hs')).nonneg (by positivity)
    _ = _ := by ring

#print axioms SquareFits.mean
#print axioms SquareFits.ratio
#print axioms SquareFits.bound
#print axioms SquareFits.controlled_part
end ADM.Slice
