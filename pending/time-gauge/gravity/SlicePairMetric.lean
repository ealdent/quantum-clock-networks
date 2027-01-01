import SlicePairNear

/-! # Joint inverse and covariant components, with only local block inversion -/
noncomputable section
namespace ADM.Slice.Pair
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : X → ℝ} {x y p q : X} {h t s : ℝ}
variable {G : Field E} {f : Frame}

variable {g : ℝ → X → Block E}

/-- Two-sided inverse only near the chosen time, separately at each point.
The supplied field g can take arbitrary values elsewhere. -/
def LocalInverse (G : Field E) (g : ℝ → X → Block E) (t : ℝ) : Prop :=
  ∀ x, ∀ᶠ s in 𝓝 t, g s x * tiltMatrix (G s x) = 1 ∧ tiltMatrix (G s x) * g s x = 1

/-- Both index positions in a single family, for means using any combination. -/
def jointReads (G : Field E) (g : ℝ → X → Block E) : Index ⊕ Index → ℝ → X → Op E
  | .inl i => inverseReads G i
  | .inr i => metricReads g i

namespace Covers

theorem near_joint (c : Covers f t h G) (hg : LocalInverse G g t)
    (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ i j, Commute (jointReads G g i t x) (jointReads G g j s y) := by
  have hx := (hg x).self_of_nhds
  filter_upwards [c.near_entries hxy, hg y] with s he hy
  letI : Invertible (tiltMatrix (G t x)) := ⟨g t x, hx.1, hx.2⟩
  letI : Invertible (tiltMatrix (G s y)) := ⟨g s y, hy.1, hy.2⟩
  rintro (i | i) (j | j)
  · exact he i.1 i.2 j.1 j.2
  · exact (tilt_inverse_entry_commute (M := tiltMatrix (G s y))
      (fun a b => (he i.1 i.2 a b).symm) j.1 j.2).symm
  · exact tilt_inverse_entry_commute (M := tiltMatrix (G t x))
      (fun a b => he a b j.1 j.2) i.1 i.2
  · exact tilt_inverses_commute he i.1 i.2 j.1 j.2

theorem near_metric (c : Covers f t h G) (hg : LocalInverse G g t)
    (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ i j k l, Commute (g t x i j) (g s y k l) :=
  (c.near_joint hg hxy).mono fun _ he i j k l => he (.inr (i,j)) (.inr (k,l))

theorem dense_joint (c : Covers f t h G) (hg : LocalInverse G g t) :
    DenseReads (jointReads G g) t := by
  apply DenseReads.of_periodic
  intro i j x y hxy
  exact (c.near_joint hg hxy).mono fun _ he => he i j

theorem dense_metric (c : Covers f t h G) (hg : LocalInverse G g t) :
    DenseReads (metricReads g) t := by
  apply DenseReads.of_periodic
  intro i j x y hxy
  exact (c.near_metric hg hxy).mono fun _ he => he i.1 i.2 j.1 j.2

theorem dense_invOf [∀ s x, Invertible (tiltMatrix (G s x))] (c : Covers f t h G) :
    DenseReads (metricReads (fun s x => ⅟(tiltMatrix (G s x)))) t :=
  c.dense_metric (fun _ => Eventually.of_forall fun _ => ⟨invOf_mul_self _, mul_invOf_self _⟩)

end Covers
#print axioms Covers.near_joint
#print axioms Covers.dense_joint
#print axioms Covers.dense_metric
#print axioms Covers.dense_invOf
end ADM.Slice.Pair
