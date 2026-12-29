import SignalInfo.Extension.Trace

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive bounded operator of trace one in a countable orthonormal basis. -/
structure State (b : HilbertBasis ℕ ℂ H) where
  op : H →L[ℂ] H
  pos : 0 ≤ op
  mass : HasSum (fun i => (⟪b i,op (b i)⟫_ℂ).re) 1

variable {b : HilbertBasis ℕ ℂ H}

theorem State.hs (X : State b) : HS b (CFC.sqrt X.op) := by
  refine X.mass.summable.congr fun i => ?_
  rw [← sqrtPair X.pos]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

def sectionOf (A : H →L[ℂ] H) {d : ℕ} (v : Fin d → H) : CMat (Fin d) :=
  Matrix.of fun i j => ⟪v i,A (v j)⟫_ℂ

theorem sectionPos {A : H →L[ℂ] H} (a : 0 ≤ A) {d : ℕ} (v : Fin d → H) :
    (sectionOf A v).PosSemidef := by
  convert Matrix.posSemidef_gram ℂ (fun i => CFC.sqrt A (v i)) using 1
  ext i j
  exact (sqrtPair a _ _).symm

def coordinates (X : State b) : Density where
  ρ i j := ⟪b i,X.op (b j)⟫_ℂ
  pos m := sectionPos X.pos (fun i : Fin m => b i)
  diag _ := ((nonneg_iff_isPositive _).mp X.pos).inner_nonneg_right _
  mass := X.mass

theorem defectPos {C : H →L[ℂ] H} (c : ‖C‖ ≤ 1) : 0 ≤ 1 - star C * C := by
  rw [nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff]
  refine ⟨by simp [IsSelfAdjoint],?_⟩
  intro x
  have l : ‖C x‖ ≤ ‖x‖ := C.le_of_opNorm_le c x |>.trans_eq (one_mul _)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    star_eq_adjoint,inner_sub_left,adjoint_inner_left,sub_nonneg]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  change (‖C x‖ : ℂ)^2 ≤ (‖x‖ : ℂ)^2
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow]
  exact Complex.le_def.mpr ⟨pow_le_pow_left₀ (norm_nonneg _) l 2,rfl⟩

theorem jointContraction (X Y : State b) {C : H →L[ℂ] H} (c : ‖C‖ ≤ 1) :
    Joint (coordinates X) (coordinates Y)
      (fun i j => ⟪C (CFC.sqrt X.op (b i)), CFC.sqrt Y.op (b j)⟫_ℂ) := by
  intro m
  let a (i : Fin m) := CFC.sqrt X.op (b i)
  let d (j : Fin m) := CFC.sqrt Y.op (b j)
  let V : Fin m ⊕ Fin m → H := Sum.elim (fun i => C (a i)) d
  let W : Fin m ⊕ Fin m → H :=
    Sum.elim (fun i => CFC.sqrt (1 - star C * C) (a i)) (fun _ => 0)
  convert (Matrix.posSemidef_gram ℂ V).add (Matrix.posSemidef_gram ℂ W) using 1
  ext (i|i) (j|j) <;> simp only [Matrix.add_apply,Matrix.gram_apply,V,W,corner,coordinates,
    Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,of_apply,conjTranspose_apply,Complex.star_def,inner_conj_symm,
    inner_zero_right,inner_zero_left,add_zero]
  · rw [sqrtPair (defectPos c),ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,star_eq_adjoint,inner_sub_right,adjoint_inner_right,
      add_sub_cancel,show ⟪a i,a j⟫_ℂ = _ from sqrtPair X.pos (b i) (b j)]
  · rfl
  · rfl
  · exact (sqrtPair Y.pos (b i) (b j)).symm

end SignalRead.Extension
