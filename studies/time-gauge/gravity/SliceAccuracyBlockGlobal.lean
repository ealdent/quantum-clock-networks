import SliceAccuracyBlock

/-! # A global stability bound, including the large-error regime -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] [DecidableEq σ] {ε δ : ℝ}

variable [Fintype σ] (D : Device ι) (s : ι → σ) (hs : Function.Surjective s)

/-- The constant depends only on the number of labels and geometry groups. -/
def blockConstant (ι σ : Type) [Fintype ι] [Fintype σ] : ℝ :=
  max (42*(Fintype.card σ:ℝ)*(Fintype.card ι:ℝ)^2 + 2*(Fintype.card ι:ℝ))
    (8*(Fintype.card σ:ℝ)^2*(Fintype.card ι:ℝ)^2)

theorem blockConstant_nonneg (ι σ : Type) [Fintype ι] [Fintype σ] :
    0 ≤ blockConstant ι σ := le_max_of_le_right (by positivity)

include hs in
/-- No threshold on δ. Outside the informative regime the norm guarantee
allows a single certain label, an admissible POVM on the same space. -/
theorem block_repair_global (hd : 0 ≤ δ)
    (hx : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ δ) :
    ∃ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧
      (∑ i, R i = 1) ∧ (∀ i j, s i ≠ s j → R i * R j = 0) ∧
      ∀ i, ‖R i - D.effect i‖ ≤ blockConstant ι σ * δ := by
  by_cases hc : 4 * (Fintype.card σ:ℝ)^2 * ((Fintype.card ι:ℝ)^2 * δ) < 1
  · obtain ⟨R,ha,hp,ht,ho,he⟩ := block_repair_spec D s hs hd hx hc
    exact ⟨R,ha,hp,ht,ho,fun i => (he i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)⟩
  have hu := not_lt.mp hc
  have htwo : 2 ≤ blockConstant ι σ * δ := by
    calc
      _ ≤ 2 * (4 * (Fintype.card σ:ℝ)^2 * ((Fintype.card ι:ℝ)^2 * δ)) :=
        le_mul_of_one_le_right (by norm_num) hu
      _ = (8*(Fintype.card σ:ℝ)^2*(Fintype.card ι:ℝ)^2) * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hn
    haveI : IsEmpty ι := ⟨fun i => hn ⟨i⟩⟩
    simp at hu
    exact (not_le.mpr one_pos) hu
  classical
  let R : ι → Op D.H := fun i => if i = i₀ then 1 else 0
  have ha (i : ι) : IsSelfAdjoint (R i) := by
    unfold R
    split
    · exact IsSelfAdjoint.one _
    exact IsSelfAdjoint.zero _
  have hp (i : ι) (x : D.H) : 0 ≤ (⟪x,R i x⟫_ℂ).re := by
    unfold R
    split
    · rw [ContinuousLinearMap.one_apply,
        show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
      exact sq_nonneg _
    simp
  have ht : ∑ i, R i = 1 := by simp [R]
  refine ⟨R,ha,hp,ht,?_,?_⟩
  · intro i j hij
    by_cases he : i = i₀
    · have hj : j ≠ i₀ := fun hj => hij (congrArg s (he.trans hj.symm))
      simp [R,hj]
    simp [R,he]
  · intro i
    refine ((norm_sub_le _ _).trans (add_le_add (effect_norm ha hp ht i)
      (effect_norm D.self D.pos D.total i))).trans ?_
    simpa only [one_add_one_eq_two] using htwo

/-- The informative, state-independent construction fixes already separated
POVMs, even when some of their individual labels are unsharp. -/
theorem blockRepair_exact (hx : ∀ i j, s i ≠ s j → D.effect i * D.effect j = 0) :
    blockRepair D s hs = D.effect := by
  have h : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ 0 :=
    fun i j hij => by rw [hx i j hij, norm_zero]
  obtain ⟨-,-,-,-,-,he⟩ := block_repair_explicit D s hs le_rfl h (by simp)
  funext i
  simpa only [mul_zero,norm_le_zero_iff,sub_eq_zero] using he i

#print axioms block_repair_global
#print axioms blockRepair_exact
end ADM.Slice.Accuracy
