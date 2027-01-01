import SliceAccuracyBlockBase

/-! # Splitting orthogonal geometry projections back into label effects -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] [DecidableEq σ] {ε δ : ℝ}

open scoped Classical

/-- A sharp measurement of the geometry groups on a fixed fiber. -/
structure SharpBlocks [Fintype σ] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Q : σ → Op E) : Prop where
  self : ∀ u, IsSelfAdjoint (Q u)
  total : ∑ u, Q u = 1
  product : ∀ u v, Q u * Q v = if u = v then Q u else 0

namespace SharpBlocks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem contract {A : Op E} (ha : IsSelfAdjoint A) (hi : A*A = A) : ‖A‖ ≤ 1 := by
  apply A.opNorm_le_bound zero_le_one
  intro x
  have he : ⟪A x,A x⟫_ℂ = ⟪x,A (A x)⟫_ℂ := ha.isSymmetric _ _
  rw [← ContinuousLinearMap.mul_apply, hi] at he
  have h := (Complex.re_le_norm ⟪x,A x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [← he, show (⟪A x,A x⟫_ℂ).re = ‖A x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at h
  rw [one_mul]
  nlinarith [norm_nonneg x]

variable [Fintype σ] {Q : σ → Op E}

theorem idem (hq : SharpBlocks Q) (u : σ) : Q u * Q u = Q u := by
  rw [hq.product, if_pos rfl]

theorem norm (hq : SharpBlocks Q) (u : σ) : ‖Q u‖ ≤ 1 :=
  contract (hq.self u) (hq.idem u)

theorem compl_norm (hq : SharpBlocks Q) (u : σ) : ‖1 - Q u‖ ≤ 1 := by
  apply contract ((IsSelfAdjoint.one _).sub (hq.self u))
  rw [sub_mul, one_mul, mul_sub, mul_one, hq.idem, sub_self, sub_zero]

end SharpBlocks

variable (D : Device ι) (s : ι → σ) (hs : Function.Surjective s)

/-- Allocate the missing part of a compressed group to one representative.
Its choice is independent of the input state and of the tolerances. -/
def supplement (u : σ) (i : ι) : Op D.H :=
  if i = (hs u).choose then 1 - grouped s D.effect u else 0

theorem supplement_sum (u : σ) :
    (∑ i with s i = u, supplement D s hs u i) = 1 - grouped s D.effect u := by
  have h : (hs u).choose ∈ Finset.univ.filter (fun i => s i = u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs u).choose_spec⟩
  simp only [supplement, Finset.sum_ite_eq', if_pos h]

theorem supplement_self (u : σ) (i : ι) : IsSelfAdjoint (supplement D s hs u i) := by
  unfold supplement
  split
  · exact (IsSelfAdjoint.one _).sub (grouped_self D s u)
  exact IsSelfAdjoint.zero _

theorem supplement_pos (u : σ) (i : ι) (x : D.H) :
    0 ≤ (⟪x,supplement D s hs u i x⟫_ℂ).re := by
  unfold supplement
  split
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      Complex.sub_re, sub_nonneg]
    exact (grouped_bounds D s u x).2.trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  simp

/-- The new effects retain the original label space and Hilbert space. -/
def splitBlocks (Q : σ → Op D.H) (i : ι) : Op D.H :=
  Q (s i) * (D.effect i + supplement D s hs (s i) i) * Q (s i)

variable [Fintype σ] {Q : σ → Op D.H}

theorem splitBlocks_self (hq : SharpBlocks Q) (i : ι) :
    IsSelfAdjoint (splitBlocks D s hs Q i) := by
  have hp := (D.self i).add (supplement_self D s hs (s i) i)
  rw [IsSelfAdjoint,splitBlocks,star_mul,star_mul,(hq.self _).star_eq,hp.star_eq,mul_assoc]

theorem splitBlocks_pos (hq : SharpBlocks Q) (i : ι) (x : D.H) :
    0 ≤ (⟪x,splitBlocks D s hs Q i x⟫_ℂ).re := by
  have hm (y : D.H) : ⟪x,Q (s i) y⟫_ℂ = ⟪Q (s i) x,y⟫_ℂ :=
    ((hq.self (s i)).isSymmetric x y).symm
  rw [splitBlocks, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    hm, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
  exact add_nonneg (D.pos i _) (supplement_pos D s hs _ _ _)

theorem splitBlocks_grouped (hq : SharpBlocks Q) (u : σ) :
    grouped s (splitBlocks D s hs Q) u = Q u := by
  calc
    _ = ∑ i with s i = u, Q u * (D.effect i + supplement D s hs u i) * Q u := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [splitBlocks, (Finset.mem_filter.mp hi).2]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, supplement_sum]
      change Q u * (grouped s D.effect u + (1 - grouped s D.effect u)) * Q u = _
      rw [add_sub_cancel, mul_one, hq.product, if_pos rfl]

theorem splitBlocks_total (hq : SharpBlocks Q) :
    ∑ i, splitBlocks D s hs Q i = 1 := by
  rw [← grouped_sum s]
  exact (Finset.sum_congr rfl fun u _ => splitBlocks_grouped D s hs hq u).trans hq.total

theorem splitBlocks_orthogonal (hq : SharpBlocks Q) (i j : ι) (hij : s i ≠ s j) :
    splitBlocks D s hs Q i * splitBlocks D s hs Q j = 0 := by
  let A := Q (s i) * (D.effect i + supplement D s hs (s i) i)
  let B := D.effect j + supplement D s hs (s j) j
  change (A * Q (s i)) * (Q (s j) * B * Q (s j)) = _
  rw [← mul_assoc, ← mul_assoc, mul_assoc A (Q (s i)), hq.product, if_neg hij,
    mul_zero, zero_mul, zero_mul]

#print axioms splitBlocks_self
#print axioms splitBlocks_pos
#print axioms splitBlocks_grouped
#print axioms splitBlocks_total
#print axioms splitBlocks_orthogonal
end ADM.Slice.Accuracy
