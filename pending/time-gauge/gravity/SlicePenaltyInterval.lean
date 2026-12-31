import SlicePenaltyPoints

/-! # Every-time lower bounds from almost-everywhere metric realizations -/
noncomputable section
namespace ADM.Slice.Penalty
open Set Filter
open scoped Topology InnerProduct
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T κ M h t : ℝ} {R W : ℝ → Pair.Op E} {Y v : ℝ → Pair.Op F}
variable {G : Pair.Field F} {g : ℝ → X → Pair.Block F} {S : Set ℝ}
  {J : E →ₗᵢ[ℂ] F}
open MeasureTheory

/-- Deduce both versions of the error floor from the same two operators.
They hold for every embedding, uniformly over arbitrarily large readouts. -/
theorem Floor.bounds (q : Floor T κ M h R W) (ht : |t| ≤ T) {A B : Pair.Op F}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (L : E →ₗᵢ[ℂ] F) :
    price κ M * h ≤ cost L A B (R t) (W t) ∧
    price κ M * h ≤ additive L A B (R t) (W t) := by
  have he := q.approximate ht (noise_bounds L ha hb hc)
  exact ⟨he,he.trans (cost_le_additive ha hb _ _)⟩

/-- A countable exceptional set suffices for simultaneous estimates over
all embeddings. Self-adjointness and differentiability need hold only
on the possibly sparse set being tested. -/
theorem Floor.sparse_approx (q : Floor T κ M h R W) (hS : ∀ t ∈ S, |t| ≤ T)
    (hf : ∀ t ∈ S, Fits G g t (Y t)) (hd : ∀ t ∈ S, DifferentiableAt ℝ Y t)
    (hy : ∀ t ∈ S, IsSelfAdjoint (Y t)) :
    {t ∈ S | ¬ ∀ L : E →ₗᵢ[ℂ] F,
      price κ M * h ≤ cost L (Y t) (_root_.deriv Y t) (R t) (W t) ∧
      price κ M * h ≤ additive L (Y t) (_root_.deriv Y t) (R t) (W t)}.Countable := by
  apply ((isolated_countable S).union (Fits.countable G g Y (_root_.deriv Y))).mono
  rintro t ⟨hs,hn⟩
  by_cases hu : UniqueDiffWithinAt ℝ S t
  · have hd' := (hd t hs).hasDerivAt
    exact Or.inr ⟨hf t hs,hd',fun hc =>
      hn (q.bounds (hS t hs) (hy t hs) (selfAdjoint_at hs hu hd' hy) hc)⟩
  · exact Or.inl ⟨hs,hu⟩

/-- A norm-continuous derivative extends the approximation bounds even
to missing fit times and to the two endpoints. -/
theorem Floor.window_approx (q : Floor T κ M h R W)
    (hf : ∀ᵐ y ∂volume.restrict (Ioo (-T) T), Fits G g y (Y y))
    (hd : ∀ y ∈ Icc (-T) T, HasDerivAt Y (v y) y)
    (hv : ContinuousOn v (Icc (-T) T))
    (hy : ∀ y ∈ Icc (-T) T, IsSelfAdjoint (Y y)) (ht : |t| ≤ T) (L : E →ₗᵢ[ℂ] F) :
    price κ M * h ≤ cost L (Y t) (v t) (R t) (W t) ∧
    price κ M * h ≤ additive L (Y t) (v t) (R t) (W t) := by
  have hp : -T < T := neg_lt_self q.duration
  have hs : t ∈ Icc (-T) T := abs_le.mp ht
  exact q.bounds ht (hy t hs) (rate_selfAdjoint hp hs (hd t hs) hy)
    (Fits.closedRate (G:=G) (g:=g) hp hf hd hv t hs) L

/-- Exact matching of the reading alone suffices on the interval. -/
theorem Floor.window_exact (q : Floor T κ M h R W)
    (hf : ∀ᵐ y ∂volume.restrict (Ioo (-T) T), Fits G g y (Y y))
    (hd : ∀ y ∈ Icc (-T) T, HasDerivAt Y (v y) y)
    (hv : ContinuousOn v (Icc (-T) T))
    (hy : ∀ y ∈ Icc (-T) T, IsSelfAdjoint (Y y))
    (he : ∀ y ∈ Icc (-T) T, compress J (Y y) = R y) (ht : |t| ≤ T) :
    compress J (v t) = W t ∧ κ^2*h^2/4 ≤ ‖intrinsic J (Y t)‖ * ‖intrinsic J (v t)‖ := by
  have hp : -T < T := neg_lt_self q.duration
  have hs : t ∈ Icc (-T) T := abs_le.mp ht
  exact q.exactAt ht hs (uniqueDiffOn_Icc hp t hs) (hd t hs) hy
    (Fits.closedRate (G:=G) (g:=g) hp hf hd hv t hs) he

#print axioms Floor.bounds
#print axioms Floor.sparse_approx
#print axioms Floor.window_approx
#print axioms Floor.window_exact
end ADM.Slice.Penalty
