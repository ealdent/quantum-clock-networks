import SliceSampleAction
import SliceCell

/-! # Finite frame samples as scalar tests tensored with Hilbert packets -/
noncomputable section
namespace ADM.Slice.Sample
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : Frame} {S : Finset X} {U : Surface → Surface}

def tensor (Φ : ↥(domain f S ℂ)) (ψ : E) : ↥(domain f S E) :=
  post f S ((ContinuousLinearMap.id ℂ ℂ).smulRight ψ) Φ

@[simp] theorem tensor_apply (Φ : ↥(domain f S ℂ)) (ψ : E) (A : Surface) :
    (tensor Φ ψ).val A = Φ.val A • ψ := rfl

@[simp] theorem tensor_zero (Φ : ↥(domain f S ℂ)) :
    tensor Φ (0:E) = 0 := Subtype.ext (funext fun A => smul_zero (Φ.val A))

theorem post_tensor (L : E →L[ℂ] F) (Φ : ↥(domain f S ℂ)) (ψ : E) :
    post f S L (tensor Φ ψ) = tensor Φ (L ψ) :=
  Subtype.ext (funext fun A => L.map_smul (Φ.val A) ψ)

theorem tensor_generator (h : ℝ) (hu : Direction f S U) (Φ : ↥(domain f S ℂ)) (ψ : E) :
    generator E h hu (tensor Φ ψ) = tensor (generator ℂ h hu Φ) ψ :=
  (post_generator ((ContinuousLinearMap.id ℂ ℂ).smulRight ψ) h hu Φ).symm

variable {b : Direct.Bundle} {T : ℝ → Surface → ℂ}
  {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Scalar test evaluated at the frame indicated by the real label. -/
def pick (ht : Direct.Symbolic b S T) (r : ℝ) : ↥(domain b.patch S ℂ) :=
  ⟨T (b.p r),ht.test _ (b.inside r)⟩

@[simp] theorem pick_apply (ht : Direct.Symbolic b S T) (r : ℝ) (A : Surface) :
    (pick ht r).val A = T (b.p r) A := rfl

def atom (ht : Direct.Symbolic b S T) (ψ : Shift.H) (tag : ℝ → ι)
    (hm : Measurable tag) (r : ι → ℝ) : ↥(domain b.patch S Shift.H) :=
  ∑ i, tensor (pick ht (r i)) (Cell.proj tag hm i ψ)

theorem post_proj_atom (ht : Direct.Symbolic b S T) (ψ : Shift.H) (tag : ℝ → ι)
    (hm : Measurable tag) (r : ι → ℝ) (i : ι) :
    post b.patch S (Cell.proj tag hm i) (atom ht ψ tag hm r) =
      tensor (pick ht (r i)) (Cell.proj tag hm i ψ) := by
  classical
  rw [atom,map_sum]
  rw [Finset.sum_eq_single i]
  · rw [post_tensor,← ContinuousLinearMap.mul_apply,Cell.proj_mul,if_pos rfl]
  · intro j _ hj
    rw [post_tensor,← ContinuousLinearMap.mul_apply,Cell.proj_mul,if_neg (Ne.symm hj),
      ContinuousLinearMap.zero_apply,tensor_zero]
  exact fun hi => (hi (Finset.mem_univ i)).elim

theorem atom_ae (ht : Direct.Symbolic b S T) (ψ : Shift.H) (tag : ℝ → ι)
    (hm : Measurable tag) (r : ι → ℝ) (A : Surface) :
    ⇑((atom ht ψ tag hm r).val A) =ᵐ[volume]
      fun η => T (b.p (r (tag η))) A * ψ η := by
  let Y := (atom ht ψ tag hm r).val A
  have he (i : ι) : Cell.proj tag hm i Y = T (b.p (r i)) A • Cell.proj tag hm i ψ :=
    congrArg (fun Z : ↥(domain b.patch S Shift.H) => Z.val A) (post_proj_atom ht ψ tag hm r i)
  have ha (i : ι) : ∀ᵐ η ∂volume, tag η = i → Y η = T (b.p (r i)) A * ψ η := by
    filter_upwards [Cell.proj_ae tag hm i Y,Cell.proj_ae tag hm i ψ,
      Lp.coeFn_smul (T (b.p (r i)) A) (Cell.proj tag hm i ψ)] with η h₁ h₂ h₃ hi
    have hη : η ∈ {y | tag y = i} := hi
    rw [he i,h₃,Pi.smul_apply,h₂,indicator_of_mem hη,indicator_of_mem hη,smul_eq_mul] at h₁
    exact h₁.symm
  filter_upwards [ae_all_iff.mpr ha] with η hη
  exact hη (tag η) rfl

#print axioms post_tensor
#print axioms tensor_generator
#print axioms atom
#print axioms post_proj_atom
#print axioms atom_ae
end ADM.Slice.Sample
