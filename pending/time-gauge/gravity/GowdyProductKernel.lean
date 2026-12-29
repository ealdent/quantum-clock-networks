import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive kernel for finite changes of a reference tensor

For each finite family a finite-dimensional subspace contains all the
vectors at a given site. Resolving the identity in that subspace proves
positivity after multiplication by the one-site Gram matrix. -/
noncomputable section
namespace ADM.Gowdy.Product
open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 980000

abbrev Vacuum (H : Type) [NormedAddCommGroup H] := {h : H // ‖h‖ = 1}
abbrev Op (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H ≃ₗᵢ[ℂ] H

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Word (h : Vacuum H) := {f : ℕ → H // ∃ N : ℕ, ∀ i ≥ N, f i = h.val}

def reference (h : Vacuum H) : Word h := ⟨fun _ => h.val,0,fun _ _ => rfl⟩

theorem vacuum_inner (h : Vacuum H) : ⟪h.val,h.val⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h.property]
  simp

namespace Gram

variable {ι : Type}

def Positive (K : ι → ι → ℂ) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℂ),
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K i j).re

theorem one : Positive (fun _ _ : ι => 1) := by
  intro s c
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

theorem resolve (s : Finset ι) (v : ι → H) :
    ∃ (d : ℕ) (u : Fin d → ι → ℂ), ∀ i ∈ s, ∀ j ∈ s,
      ∑ l, conj (u l i) * u l j = ⟪v i,v j⟫_ℂ := by
  classical
  let V := Submodule.span ℂ (v '' (s : Set ι))
  haveI : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image v)
  let B := stdOrthonormalBasis ℂ V
  have hv (i : ι) (hi : i ∈ s) : v i ∈ V :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  refine ⟨_,fun l i => ⟪(B l : H),v i⟫_ℂ,fun i hi j hj => ?_⟩
  simp only [inner_conj_symm]
  exact B.sum_inner_mul_inner ⟨v i,hv i hi⟩ ⟨v j,hv j hj⟩

theorem Positive.mul {K : ι → ι → ℂ} (hK : Positive K) (v : ι → H) :
    Positive (fun i j => K i j * ⟪v i,v j⟫_ℂ) := by
  intro s c
  obtain ⟨d,u,hu⟩ := resolve s v
  let a := fun l i => c i * u l i
  have he : (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * (K i j * ⟪v i,v j⟫_ℂ)) =
      ∑ l : Fin d, ∑ i ∈ s, ∑ j ∈ s, conj (a l i) * a l j * K i j := by
    rw [Finset.sum_comm (s := Finset.univ) (t := s)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := s)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hu i hi j hj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [a,map_mul]
    ring
  rw [he, Complex.re_sum]
  exact Finset.sum_nonneg fun l _ => hK s (a l)

theorem prefix_pos (v : ι → ℕ → H) (N : ℕ) :
    Positive (fun i j => ∏ n ∈ Finset.range N, ⟪v i n,v j n⟫_ℂ) := by
  induction N with
  | zero => simpa using (one (ι := ι))
  | succ N ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (fun i => v i N)

end Gram

variable {h : Vacuum H}

def level (f : Word h) := f.property.choose

omit [InnerProductSpace ℂ H] in
theorem after_level (f : Word h) (i : ℕ) (hi : level f ≤ i) : f.val i = h.val :=
  f.property.choose_spec i hi

def kernel (f g : Word h) : ℂ :=
  ∏ i ∈ Finset.range (max (level f) (level g)), ⟪f.val i,g.val i⟫_ℂ

theorem kernel_eq (f g : Word h) {N : ℕ} (hf : ∀ i ≥ N, f.val i = h.val)
    (hg : ∀ i ≥ N, g.val i = h.val) :
    kernel f g = ∏ i ∈ Finset.range N, ⟪f.val i,g.val i⟫_ℂ := by
  have extend (n m : ℕ) (hn : ∀ i ≥ n, f.val i = h.val) (hm : ∀ i ≥ n, g.val i = h.val)
      (hle : n ≤ m) :
      (∏ i ∈ Finset.range n, ⟪f.val i,g.val i⟫_ℂ) =
        ∏ i ∈ Finset.range m, ⟪f.val i,g.val i⟫_ℂ := by
    refine Finset.prod_subset (Finset.range_mono hle) fun i _ hi => ?_
    have hge : n ≤ i := le_of_not_gt fun hlt => hi (Finset.mem_range.mpr hlt)
    rw [hn i hge,hm i hge,vacuum_inner]
  unfold kernel
  rcases le_total N (max (level f) (level g)) with hl|hl
  · exact (extend _ _ hf hg hl).symm
  · exact extend _ _ (fun i hi => after_level f i ((le_max_left _ _).trans hi))
      (fun i hi => after_level g i ((le_max_right _ _).trans hi)) hl

theorem kernel_conj (f g : Word h) : conj (kernel g f) = kernel f g := by
  simp only [kernel, map_prod, inner_conj_symm, max_comm (level g) (level f)]

theorem kernel_pos : Gram.Positive (kernel (h := h)) := by
  classical
  intro s c
  let N := s.sup level
  have hs (f : Word h) (hf : f ∈ s) (i : ℕ) (hi : N ≤ i) : f.val i = h.val :=
    after_level f i ((Finset.le_sup hf).trans hi)
  have e : (∑ f ∈ s, ∑ g ∈ s, conj (c f) * c g * kernel f g) =
      ∑ f ∈ s, ∑ g ∈ s, conj (c f) * c g *
        ∏ i ∈ Finset.range N, ⟪f.val i,g.val i⟫_ℂ := by
    refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => ?_
    rw [kernel_eq f g (hs f hf) (hs g hg)]
  rw [e]
  exact Gram.prefix_pos (fun f : Word h => f.val) N s c

#print axioms Gram.resolve
#print axioms Gram.prefix_pos
#print axioms kernel_eq
#print axioms kernel_pos
end ADM.Gowdy.Product
