import SliceSelectorGrid

/-! # Optimal leading constants under orthogonality of distinct outputs -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000
attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap LocalAction.Torus Reduction
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {I : E →ₗᵢ[ℂ] F} {U : X → F →ₗᵢ[ℂ] F} {w : X → F} {δ : ℝ}

omit [CompleteSpace F] in
theorem sum_sq {ι : Type} [Fintype ι] (f : ι → F)
    (h : ∀ i j, i ≠ j → ⟪f i,f j⟫_ℂ = 0) :
    ‖∑ i, f i‖^2 = ∑ i, ‖f i‖^2 := by
  classical
  have he (i : ι) : ⟪f i,∑ j, f j⟫_ℂ = ⟪f i,f i⟫_ℂ := by
    rw [inner_sum,Finset.sum_eq_single i]
    · exact fun j _ hj => h i j hj.symm
    · simp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),sum_inner,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he,inner_self_eq_norm_sq]

/-- At fixed resolution, translates separated by more than δ are assumed
orthogonal on just this input. A commutator condition alone would not suffice. -/
theorem grid_cost (q : Fixed I U) (hw : ∀ d x, U d (w x) = w (d+x))
    (ho : ∀ x y, δ < chord x y → ⟪w x,w y⟫_ℂ = 0)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hd : δ < Real.sin (π/(n:ℝ))) :
    (n:ℝ)^3 * ‖(I.toContinuousLinearMap†) (w 0)‖^2 ≤ ‖w 0‖^2 := by
  let f := fun p : Fin 3 → Fin n => w (lattice n p)
  have hs : ‖∑ p, f p‖^2 = (n:ℝ)^3 * ‖w 0‖^2 := by
    rw [sum_sq f (fun _ _ hp => ho _ _ (hd.trans_le (lattice_separation hp)))]
    simp only [f,LocalForm.output_norm hw,Finset.sum_const,Finset.card_univ,grid_card,
      nsmul_eq_mul,Nat.cast_pow]
  have hp (p : Fin 3 → Fin n) :
      (I.toContinuousLinearMap†) (f p) = (I.toContinuousLinearMap†) (w 0) := by
    simpa only [hw,add_zero] using q.adjoint_shift (lattice n p) (w 0)
  have hm : ‖(I.toContinuousLinearMap†) (∑ p, f p)‖ ≤ ‖∑ p, f p‖ := by
    apply ((I.toContinuousLinearMap†).le_opNorm _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) I.norm_toContinuousLinearMap_le
  have ht := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [hs,map_sum] at ht
  simp only [hp,Finset.sum_const,Finset.card_univ,grid_card] at ht
  rw [← Nat.cast_smul_eq_nsmul ℝ (n^3),norm_smul,Nat.cast_pow,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n:ℝ)^3)] at ht
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)^3 by positivity)).mp
  convert ht using 1
  ring

theorem packing (q : Fixed I U) (hw : ∀ d x, U d (w x) = w (d+x))
    (ho : ∀ x y, δ < chord x y → ⟪w x,w y⟫_ℂ = 0)
    (hd : 0 < δ) (hu : δ ≤ π/6) :
    (π/δ - 2)^3 * ‖(I.toContinuousLinearMap†) (w 0)‖^2 ≤ ‖w 0‖^2 := by
  obtain ⟨n,hlo,hn,hg⟩ := lattice_size hd hu
  apply le_trans _ (grid_cost q hw ho hn hg)
  have h : 6 ≤ π/δ := (le_div_iff₀ hd).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlo 3) (sq_nonneg _)

#print axioms grid_cost
#print axioms packing
end ADM.Slice.Selector
