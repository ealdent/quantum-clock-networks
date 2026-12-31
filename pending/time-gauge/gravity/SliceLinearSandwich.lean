import SliceLinearDefect

/-! # A second order remainder for the observed return -/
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
variable [DecidableEq ι] (D : Device ι) {ρ : ℝ}

def returns (D : Device ι) (x : Row ι) (i : ι) : Op D.H :=
  ∑ j, (pairSum x i j : ℂ) • (D.effect i * D.effect j * D.effect i)

def quadratic (D : Device ι) (x : Row ι) (i : ι) : Op D.H :=
  ∑ j, ∑ k, (x (j,k) : ℂ) • (defect D i j * defect D k i)

theorem sandwich (x : Row ι) (hx : ∀ j, x (j,j) = 0) (i : ι) :
    D.effect i * action D.effect x * D.effect i = returns D x i + quadratic D x i := by
  change D.effect i * (∑ j, ∑ k, (x (j,k) : ℂ) • (D.effect j * D.effect k)) * D.effect i =
    returns D x i + quadratic D x i
  simp only [Finset.mul_sum,Finset.sum_mul,sandwich_entry D x hx,Finset.sum_add_distrib,
    returns,quadratic,pairSum,Complex.ofReal_add,add_smul]
  congr 2
  · rw [Finset.sum_comm]
    simp
  · simp

def rowCost (x : Row ι) : ℝ :=
  ∑ j, ∑ k, |x (j,k)| * (Fintype.card ι + 1 : ℝ)^2

omit [DecidableEq ι] in
theorem rowCost_nonneg (x : Row ι) : 0 ≤ rowCost x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem quadratic_norm (hr : 0 ≤ ρ) (hp : ∀ j k, j ≠ k → ‖D.effect j * D.effect k‖ ≤ ρ)
    (x : Row ι) (i : ι) : ‖quadratic D x i‖ ≤ rowCost x * ρ^2 := by
  simp only [quadratic,rowCost,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← mul_pow,sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (defect_norm D hr hp i j)
    (defect_norm D hr hp k i) (norm_nonneg _) (by positivity))

omit [DecidableEq ι] in
theorem returns_norm (hr : 0 ≤ ρ) (hp : ∀ j k, j ≠ k → ‖D.effect j * D.effect k‖ ≤ ρ)
    (x : Row ι) (hx : ∀ j, x (j,j) = 0) (i : ι) :
    ‖returns D x i‖ ≤ ‖action D.effect x‖ + rowCost x * ρ^2 := by
  classical
  have hi := effect_norm D.self D.pos D.total i
  rw [eq_sub_of_add_eq (sandwich D x hx i).symm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (quadratic_norm D hr hp x i))
  exact (norm_mul_le _ _).trans <| by
    simpa using mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) hi (norm_nonneg _) (by positivity)
#print axioms sandwich
#print axioms rowCost_nonneg
#print axioms quadratic_norm
#print axioms returns_norm

end Accuracy

end ADM.Slice
