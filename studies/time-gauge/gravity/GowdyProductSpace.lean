import GowdyProductKernel
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # The incomplete tensor product as a Hilbert completion

Formal linear combinations of words have a positive semidefinite form.
Completion of the resulting seminormed space identifies all null
combinations, including the multilinearity relations. -/
noncomputable section
namespace ADM.Gowdy.Product
open UniformSpace Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

abbrev Formal (h : Vacuum H) := Word h →₀ ℂ

def form (f g : Formal h) : ℂ :=
  f.sum fun i a => g.sum fun j b => conj a * b * kernel i j

theorem form_conj (f g : Formal h) : conj (form g f) = form f g := by
  simp only [form, Finsupp.sum, map_sum, map_mul, starRingEnd_self_apply, kernel_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_add (f g a : Formal h) : form (f+g) a = form f a + form g a := by
  unfold form
  rw [Finsupp.sum_add_index']
  · simp
  · intro i x y
    simp only [map_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]

theorem form_smul (f g : Formal h) (c : ℂ) : form (c • f) g = conj c * form f g := by
  unfold form
  rw [Finsupp.sum_smul_index (by simp)]
  simp only [Finsupp.sum, map_mul, mul_assoc, Finset.mul_sum]

theorem form_single (f g : Word h) :
    form (Finsupp.single f 1) (Finsupp.single g 1) = kernel f g := by
  simp [form]

def core (h : Vacuum H) : PreInnerProductSpace.Core ℂ (Formal h) where
  inner := form
  conj_inner_symm := form_conj
  re_inner_nonneg f := kernel_pos f.support f
  add_left := form_add
  smul_left := form_smul

instance formalGroup (h : Vacuum H) : SeminormedAddCommGroup (Formal h) :=
  letI := core h
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance formalInner (h : Vacuum H) : InnerProductSpace ℂ (Formal h) :=
  letI := core h
  letI : NormedSpace ℂ (Formal h) := InnerProductSpace.Core.toNormedSpace
  { core h with
    norm_sq_eq_re_inner := fun x => by
      change Real.sqrt (form x x).re ^ 2 = (form x x).re
      exact Real.sq_sqrt (kernel_pos x.support x) }

abbrev Space (h : Vacuum H) := Completion (Formal h)

def embed (h : Vacuum H) : Formal h →ₗᵢ[ℂ] Space h := Completion.toComplₗᵢ

def ket (f : Word h) : Space h := embed h (Finsupp.single f 1)

theorem inner_ket_kernel (f g : Word h) : ⟪ket f,ket g⟫_ℂ = kernel f g := by
  change ⟪((Finsupp.single f 1 : Formal h) : Space h),
    ((Finsupp.single g 1 : Formal h) : Space h)⟫_ℂ = _
  rw [Completion.inner_coe]
  exact form_single f g

theorem inner_ket (f g : Word h) {N : ℕ} (hf : ∀ i ≥ N, f.val i = h.val)
    (hg : ∀ i ≥ N, g.val i = h.val) :
    ⟪ket f,ket g⟫_ℂ = ∏ i ∈ Finset.range N, ⟪f.val i,g.val i⟫_ℂ :=
  (inner_ket_kernel f g).trans (kernel_eq f g hf hg)

theorem reference_norm (h : Vacuum H) : ‖ket (reference h)‖ = 1 := by
  have he := inner_ket (reference h) (reference h) (N := 0) (fun _ _ => rfl) (fun _ _ => rfl)
  have hn : ‖ket (reference h)‖^2 = (⟪ket (reference h),ket (reference h)⟫_ℂ).re :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ket (reference h))
  rw [he, Finset.range_zero, Finset.prod_empty, Complex.one_re] at hn
  nlinarith [norm_nonneg (ket (reference h))]

theorem embed_dense (h : Vacuum H) : DenseRange (embed h) := Completion.denseRange_coe

theorem embed_sum (x : Formal h) : embed h x = ∑ i ∈ x.support, x i • ket i := by
  have he : (∑ i ∈ x.support, x i • (Finsupp.single i 1 : Formal h)) = x := by
    simp only [Finsupp.smul_single_one]
    exact Finsupp.sum_single x
  nth_rw 1 [← he]
  simp only [ket,map_sum,map_smul]

theorem induction {P : Space h → Prop} (x : Space h)
    (hclosed : IsClosed {y | P y}) (hket : ∀ f : Word h, P (ket f))
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a+b))
    (hsmul : ∀ (c : ℂ) a, P a → P (c • a)) : P x := by
  refine (embed_dense h).induction_on x hclosed fun a => ?_
  rw [embed_sum]
  exact Finset.sum_induction _ P hadd hzero (fun i _ => hsmul _ _ (hket i))

#print axioms form_conj
#print axioms formalInner
#print axioms inner_ket
#print axioms reference_norm
#print axioms induction
end ADM.Gowdy.Product
