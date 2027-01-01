import TorusQuadraticMatrixBase

/-! # Exact action in every spectator block -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Encoding
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (neutral End AllMode AllOcc Space momentum ket)
open AntiWick.Infinite.Occupation (fock_mass)
open Letters (Rest rest inside_add outside_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Finset Site} {μ : ι → AllOcc}

variable [CompleteSpace E] (ha : ∀ i, Inside A (μ i)) (hm : ∀ i, momentum (μ i) = 0)
  (hi : Function.Injective μ) (e : ι → E) (B : E →L[ℂ] E)

/-- A general coordinate, including active sectors not in the selected list. -/
theorem encode_coord (x : ↥neutral) (κ : AllOcc) :
    ((encode ha hm e B).val x).val κ =
      ∑ i, ∑ j, ⟪e i,B (e j)⟫_ℂ *
        (if insideOcc A κ = μ i then x.val (μ j + outsideOcc A κ) else 0) := by
  simp only [encode_val,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,letter_apply,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Letters.full_coord (ha i)]

theorem encode_outside (x : ↥neutral) (κ : AllOcc) (hκ : insideOcc A κ ∉ range μ) :
    ((encode ha hm e B).val x).val κ = 0 := by
  have h (i : ι) : insideOcc A κ ≠ μ i := fun h' => hκ ⟨i,h'.symm⟩
  simp only [encode_coord,if_neg (h _),mul_zero,Finset.sum_const_zero]

include hi in
theorem encode_row (x : ↥neutral) (r : Rest A) (i : ι) :
    ((encode ha hm e B).val x).val (μ i + r.val) =
      ∑ j, ⟪e i,B (e j)⟫_ℂ * x.val (μ j + r.val) := by
  rw [encode_coord,inside_add (ha i),outside_add (ha i),Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _)]
  · simp only [ite_true]
  intro k _ h
  simp only [if_neg (hi.ne h.symm),mul_zero,Finset.sum_const_zero]

include hi in
theorem encode_ket (j : ι) :
    (encode ha hm e B).val (ket (μ j) (hm j)) =
      ∑ i, ⟪e i,B (e j)⟫_ℂ • ket (μ i) (hm i) := by
  simp only [encode_val,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [letter_ket]
  intro k _ hk
  have h : letter (ha i) (ha k) (hm i) (hm k) (ket (μ j) (hm j)) = 0 := by
    apply Subtype.ext
    rw [letter_basis,insideOcc_inside (ha j),if_neg (hi.ne hk.symm)]
    rfl
  rw [h,smul_zero]

#print axioms encode_coord
#print axioms encode_outside
#print axioms encode_row
#print axioms encode_ket

end ADM.Quantum.Osgood.Quadratic.Encoding
