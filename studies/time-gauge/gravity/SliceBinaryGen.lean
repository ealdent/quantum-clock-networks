import SliceBinaryGenWitness
import SliceBinaryCell

/-! # Exact failure of the sampled deformation bracket after Hardy compression -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Filter Pair MeasureTheory
open scoped InnerProductSpace InnerProduct Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {tag : ℝ → Bool}

/-- These are the two compressed cells of the same position measurement. -/
def compressed (hm : Measurable tag) (i : Bool) : Op Hardy.Space :=
  compress Hardy.embed (Cell.proj tag hm i)

theorem compressed_weights (hm : Measurable tag) :
    compressed hm = weights (compressed hm false) := by
  funext i
  cases i
  · rfl
  · change compressed hm true = 1 - compressed hm false
    apply eq_sub_iff_add_eq.mpr
    unfold compressed
    rw [← map_add,← Fintype.sum_bool,Cell.sum_proj,Hardy.compress_id]

/-- A single unit vector in the positive-energy generator domain detects
the compression error. It does not depend on the two sampled geometries. -/
theorem finite_vector (hm : Measurable tag) (hp : Cell.proj tag hm false ≠ 0)
    (hn : Cell.proj tag hm false ≠ 1) :
    ∃ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 ∧
      (compressed hm false - compressed hm false * compressed hm false) x.val ≠ 0 := by
  have g := BinaryCell.proj_gate hm false
  obtain ⟨x,hx,he⟩ := g.witness hp hn
  let Q := compressed hm false
  have hs : IsSelfAdjoint Q := compress_selfAdjoint Hardy.embed g.self
  have hi : ⟪Q x.val,Q x.val⟫_ℂ = ⟪x.val,Q (Q x.val)⟫_ℂ :=
    hs.isSymmetric x.val _
  refine ⟨x,hx,?_⟩
  intro hz
  have heq : Q x.val = Q (Q x.val) := sub_eq_zero.mp hz
  rw [← heq] at hi
  change ‖Q x.val‖^2 < (⟪x.val,Q x.val⟫_ℂ).re at he
  rw [← hi,← inner_self_eq_norm_sq (𝕜 := ℂ)] at he
  exact lt_irrefl _ he

variable (b : Direct.Bundle) (r : Bool → ℝ) {h : ℝ} {z : Jet}

/-- No regularity of the two measurable cells is required. -/
theorem compressed_failure (hm : Measurable tag)
    (hp : 0 < volume {η | tag η = false}) (hn : 0 < volume {η | tag η = true})
    (hh : h ≠ 0) (hz : z ∈ b.patch.dom)
    (hd : (b.chart (r false)).g z.1 ≠ (b.chart (r true)).g z.1) :
    ∃ i : Fin 3,
      let J := gen b (compressed hm) r h (regular_one site) (regular_zero site)
      let K := gen b (compressed hm) r h (regular_pulse site (i,false)) (regular_zero site)
      J*K-K*J ≠ raised b (compressed hm) r h (regular_one site) (regular_zero site)
        (regular_pulse site (i,false)) (regular_zero site) := by
  rw [compressed_weights]
  have hn' : 0 < volume {η | tag η = false}ᶜ := by
    rwa [show {η | tag η = false}ᶜ = {η | tag η = true} by ext η; simp]
  exact metric_failure b _ r hh ((BinaryCell.proj_gate hm false).unsharp_iff.mpr ⟨hp,hn'⟩) hz hd

/-- A concrete binary position measurement on the Hardy subspace. -/
def effects (i : Bool) : Op Hardy.Space :=
  compress Hardy.embed (Cell.proj BinaryCell.tag BinaryCell.tag_measurable i)

theorem effects_unsharp : effects false - effects false * effects false ≠ 0 := by
  have he : effects false = 1 - BinaryCell.Q := BinaryCell.false_compress
  have h : effects false - effects false * effects false = BinaryCell.Q - BinaryCell.Q * BinaryCell.Q := by
    simp only [he,sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [h]
  exact BinaryCell.Q_unsharp

/-- Actual compressed half-line cells and actual off-shell generators. -/
theorem hardy_failure (hh : h ≠ 0) (hz : z ∈ b.patch.dom)
    (hd : (b.chart (r false)).g z.1 ≠ (b.chart (r true)).g z.1) :
    ∃ i : Fin 3,
      let J := gen b effects r h (regular_one site) (regular_zero site)
      let K := gen b effects r h (regular_pulse site (i,false)) (regular_zero site)
      J*K-K*J ≠ raised b effects r h (regular_one site) (regular_zero site)
        (regular_pulse site (i,false)) (regular_zero site) := by
  rw [show effects = weights (effects false) from compressed_weights BinaryCell.tag_measurable]
  exact metric_failure b _ r hh effects_unsharp hz hd

/-- An unconditional example. No geometric nondegeneracy hypothesis remains. -/
theorem hardy_flat (hh : h ≠ 0) :
    let J := gen demo effects ends h (regular_one site) (regular_zero site)
    let K := gen demo effects ends h (regular_pulse site (0,false)) (regular_zero site)
    J*K-K*J ≠ raised demo effects ends h (regular_one site) (regular_zero site)
      (regular_pulse site (0,false)) (regular_zero site) := by
  rw [show effects = weights (effects false) from compressed_weights BinaryCell.tag_measurable]
  dsimp only
  intro he
  exact effects_unsharp (sub_eq_zero.mpr ((demo_iff (effects false) hh).mp he).symm)

#print axioms finite_vector
#print axioms compressed_failure
#print axioms hardy_failure
#print axioms hardy_flat
end ADM.Slice.Sample.Binary
