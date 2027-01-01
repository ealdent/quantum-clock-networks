import SliceTileFactors

/-! # Cross terms encode the prescribed commutator -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
variable (f : Factors G H) (P : Packets H K)

def combine (a R t α β : ℝ) : E →L[ℂ] H :=
  (α : ℂ) • f.left a R t + (β : ℂ) • f.right a R t

theorem combine_apply (a R t α β : ℝ) (v : E) :
    combine f a R t α β v = (α:ℂ) • f.left a R t v + (β:ℂ) • f.right a R t v := rfl

theorem combine_skew (hR : 0 < R) (hr : r ∈ Icc a (a+4*R)) (ht : t ∈ Icc a (a+4*R))
    (α β γ ν : ℝ) (v w : E) :
    ⟪combine f a R r α β v,combine f a R t γ ν w⟫_ℂ -
      ⟪combine f a R t γ ν v,combine f a R r α β w⟫_ℂ =
      ((α*ν+β*γ:ℝ):ℂ)*⟪v,(G r*G t-G t*G r) w⟫_ℂ := by
  have hl := f.sameL _ _ _ _ hR hr ht v w
  have hh := f.sameR _ _ _ _ hR hr ht v w
  have hs := f.both _ _ _ _ hR hr ht v w
  have hp := f.both _ _ _ _ hR ht hr v w
  rw [← neg_sub (G r * G t) (G t * G r),ContinuousLinearMap.neg_apply,inner_neg_right] at hp
  simp only [combine_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination (α:ℂ)*γ*hl + (β:ℂ)*ν*hh + (α:ℂ)*ν*hs - (β:ℂ)*γ*hp

theorem combine_norm (hR : 0 < R) (hR' : R ≤ 1) (ha : |a| ≤ 5)
    (ht : t ∈ Icc a (a+4*R)) {α β : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1) :
    ‖combine f a R t α β‖^2 ≤ 4*f.D*R := by
  have hk (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (A : E →L[ℂ] H) :
      ‖(s:ℂ) • A‖ ≤ ‖A‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hl : ‖combine f a R t α β‖ ≤ ‖f.left a R t‖ + ‖f.right a R t‖ :=
    (norm_add_le _ _).trans (add_le_add (hk α hα _) (hk β hβ _))
  obtain ⟨hb,hc⟩ := f.bound a R t ha hR hR' ht
  nlinarith [norm_nonneg (combine f a R t α β),sq_nonneg (‖f.left a R t‖-‖f.right a R t‖)]
#print axioms combine_apply
#print axioms combine_skew
#print axioms combine_norm

end Mesh

end ADM.Slice
