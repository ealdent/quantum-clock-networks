import SliceReductionNorm
import SliceSiteGrid

/-! # Translated cubic grids give the same physical mean -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

variable {A : X → Op F}

omit [CompleteSpace E] [CompleteSpace F] in
theorem Moves.average (m : Moves J T A) (n : ℕ) : Moves J T (SiteGrid.average A n) := by
  intro d z v
  simp only [SiteGrid.average,smul_apply,sum_apply]
  rw [← Complex.coe_smul (1 / (n:ℝ)^3) (∑ p, A (z + grid n p) (J v)),map_smul,
    Complex.coe_smul,map_sum]
  apply congrArg (fun x : F => (1 / (n:ℝ)^3) • x)
  apply Finset.sum_congr rfl
  intro i _
  rw [m d (z+grid n i) v,add_assoc]

theorem Moves.mean (q : Fixed J T) (m : Moves J T A) {n : ℕ} (hn : 0 < n) (x z : X) :
    compress J (SiteGrid.average A n z) = compress J (A x) := by
  rw [SiteGrid.average,map_smul_of_tower,map_sum]
  have he (p : Fin 3 → Fin n) : compress J (A (z+grid n p)) = compress J (A x) :=
    m.reduced q _ _
  simp only [he,Finset.sum_const,Finset.card_univ,grid_card,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow,smul_smul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [one_div,inv_mul_cancel₀ (pow_ne_zero _ hn'),one_smul]
#print axioms Moves.average
#print axioms Moves.mean

end Reduction

end ADM.Slice
