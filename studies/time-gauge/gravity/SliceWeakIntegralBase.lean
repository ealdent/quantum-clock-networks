import SliceQuiet

/-! # Integrating spatially varying operators by integrating their action on each vector -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : α → Op E} {a : α → ℝ} {H : β → Op E} {b : β → ℝ}

/-- The scalar envelope controls the norm, but the operator-valued map
need not be Bochner measurable or even have measurable operator norm. -/
structure WeakDensity (μ : Measure α) (F : α → Op E) (a : α → ℝ) : Prop where
  measurable : ∀ v, AEStronglyMeasurable (fun x => F x v) μ
  bound : ∀ᵐ x ∂μ, ‖F x‖ ≤ a x
  integrable : Integrable a μ
  square : Integrable (fun x => a x ^ 2) μ

namespace WeakDensity

theorem bounded [IsFiniteMeasure μ] {C : ℝ}
    (hf : ∀ v, AEStronglyMeasurable (fun x => F x v) μ)
    (hc : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) : WeakDensity μ F (fun _ => C) :=
  ⟨hf,hc,integrable_const _,integrable_const _⟩

theorem nonneg (h : WeakDensity μ F a) : ∀ᵐ x ∂μ, 0 ≤ a x :=
  h.bound.mono fun _ hx => (norm_nonneg _).trans hx

theorem restrict (h : WeakDensity μ F a) (s : Set α) : WeakDensity (μ.restrict s) F a :=
  ⟨fun v => (h.measurable v).restrict,ae_restrict_of_ae h.bound,
    h.integrable.restrict,h.square.restrict⟩

theorem vector_bound (h : WeakDensity μ F a) (v : E) :
    ∀ᵐ x ∂μ, ‖F x v‖ ≤ a x * ‖v‖ := by
  filter_upwards [h.bound] with x hx
  exact ((F x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg v))

theorem vector (h : WeakDensity μ F a) (v : E) : Integrable (fun x => F x v) μ :=
  (h.integrable.mul_const ‖v‖).mono' (h.measurable v) (h.vector_bound v)

theorem integral_le (h : WeakDensity μ F a) (v : E) :
    ‖∫ x, F x v ∂μ‖ ≤ (∫ x, a x ∂μ) * ‖v‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.integrable.mul_const _) (h.vector_bound v)

/-- The weak integral obtained from the vectorwise Bochner integral. -/
def mean [CompleteSpace E] (h : WeakDensity μ F a) : Op E :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, F x v ∂μ
      map_add' := by
        intro v w
        simp only [map_add,integral_add (h.vector v) (h.vector w)]
      map_smul' := by
        intro c v
        simp only [map_smul,integral_smul,RingHom.id_apply] }
    (∫ x, a x ∂μ) h.integral_le

variable [CompleteSpace E]

theorem mean_apply (h : WeakDensity μ F a) (v : E) :
    h.mean v = ∫ x, F x v ∂μ := rfl

theorem mean_norm (h : WeakDensity μ F a) : ‖h.mean‖ ≤ ∫ x, a x ∂μ :=
  h.mean.opNorm_le_bound (integral_nonneg_of_ae h.nonneg) h.integral_le

end WeakDensity

variable [CompleteSpace E]
def WeakRead (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ)
    (Y : Op E) (w : ℝ) :=
  ∃ F, LocalRead (jointReads G g) t F ∧
    ∃ (a : X → ℝ) (h : WeakDensity cell F a),
      Y = h.mean ∧ w = (∫ x, a x ^ 2 ∂cell)

structure WeakFits (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ) (y : Op E) : Prop where
  box : OnBox G g t
  graphs : ∃ f, GraphLaw f t G
  reads : ∃ L, Controlled (WeakRead G g t) y L

#print axioms WeakDensity.mean
#print axioms WeakDensity.mean_norm
#print axioms WeakRead
#print axioms WeakFits
end ADM.Slice
