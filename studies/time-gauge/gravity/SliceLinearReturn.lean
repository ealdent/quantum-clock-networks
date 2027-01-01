import SliceLinearSandwich
import SliceLinearLeakOverlap

/-! # A positive return row controls all its individual return probabilities -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}
variable {B : Submodule ℝ (Row ι)}

theorem return_le (D : Device ι) (x : Row ι) (hx : ∀ j, x (j,j) = 0)
    (hp : ∀ j, i ≠ j → 1 ≤ pairSum x i j) (hne : i ≠ j) :
    ‖D.effect i * D.effect j * D.effect i‖ ≤ ‖returns D x i‖ := by
  apply D.compressed_norm (norm_nonneg _)
  intro v
  let q (k : ι) := (⟪v,(D.effect i * D.effect k * D.effect i) v⟫_ℂ).re
  have hq (k : ι) : 0 ≤ q k := by
    simp only [q,ContinuousLinearMap.mul_apply]
    have hs (w : D.H) : ⟪D.effect i v,w⟫_ℂ = ⟪v,D.effect i w⟫_ℂ := (D.self i).isSymmetric _ _
    rw [← hs]
    exact D.pos k _
  have hn (k : ι) : 0 ≤ pairSum x i k := by
    by_cases he : i=k
    · subst k
      simp [pairSum,hx]
    · exact zero_le_one.trans (hp k he)
  have he : (⟪v,returns D x i v⟫_ℂ).re = ∑ k, pairSum x i k * q k := by
    simp only [returns,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      inner_sum,inner_smul_right,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,q]
  calc
    _ ≤ pairSum x i j * q j := le_mul_of_one_le_left (hq _) (hp j hne)
    _ ≤ ∑ k, pairSum x i k * q k := Finset.single_le_sum
        (f:=fun k => pairSum x i k * q k) (fun k _ => mul_nonneg (hn k) (hq k)) (Finset.mem_univ j)
    _ = _ := he.symm
    _ ≤ ‖v‖ * ‖returns D x i v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖v‖ * (‖returns D x i‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((returns D x i).le_opNorm v) (norm_nonneg _)
    _ = _ := by ring
#print axioms return_le

end Accuracy

end ADM.Slice
