import ModularTime.AreaMarkBand

/-! Successive measurement spaces for an ordered list, including the final residual.
No linear independence or lower bound on the norms is assumed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ}

def past (v : Fin m → E) (k : ℕ) : Submodule ℂ E :=
  if k ≤ m then Submodule.span ℂ {x | ∃ i : Fin m, i.val < k ∧ v i = x} else ⊤

omit [FiniteDimensional ℂ E] in
theorem past_le (v : Fin m → E) (k : ℕ) : past v k ≤ past v (k+1) := by
  unfold past
  split_ifs with h h' <;> try exact le_top
  · apply Submodule.span_mono
    rintro x ⟨i,hi,hx⟩
    exact ⟨i,by omega,hx⟩
  · omega

def select (v : Fin m → E) (k : ℕ) : E →L[ℂ] E :=
  (past v (k+1)).starProjection - (past v k).starProjection

theorem projected (U V : Submodule ℂ E) (h : U ≤ V) (x y : E) :
    ⟪V.starProjection x,U.starProjection y⟫_ℂ = ⟪x,U.starProjection y⟫_ℂ := by
  rw [V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (h (U.starProjection_apply_mem y))]

theorem select_inner (v : Fin m → E) (k : ℕ) (x y : E) :
    ⟪select v k x,select v k y⟫_ℂ =
      ⟪x,(past v (k+1)).starProjection y⟫_ℂ - ⟪x,(past v k).starProjection y⟫_ℂ := by
  have h := past_le v k
  have hx : ⟪(past v k).starProjection x,(past v (k+1)).starProjection y⟫_ℂ =
      ⟪x,(past v k).starProjection y⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right]
    exact congrArg (fun z => ⟪x,z⟫_ℂ)
      (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) y)
  simp only [select,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  rw [projected _ _ le_rfl,projected _ _ h,hx,projected _ _ le_rfl,sub_self,sub_zero]

theorem select_gram (v : Fin m → E) (x y : E) :
    (∑ k : Fin (m+1), ⟪select v k.val x,select v k.val y⟫_ℂ) = ⟪x,y⟫_ℂ := by
  have h0 : past v 0 = ⊥ := by simp [past]
  have hm : past v (m+1) = ⊤ := by simp [past]
  simp_rw [select_inner]
  rw [Fin.sum_univ_eq_sum_range (fun k => ⟪x,(past v (k+1)).starProjection y⟫_ℂ -
    ⟪x,(past v k).starProjection y⟫_ℂ),sum_range_sub
      (fun k => ⟪x,(past v k).starProjection y⟫_ℂ)]
  simp [hm,h0,Submodule.starProjection_top,Submodule.starProjection_bot]

theorem select_norm (v : Fin m → E) (x : E) :
    (∑ k : Fin (m+1), ‖select v k.val x‖^2) = ‖x‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [inner_self_eq_norm_sq_to_K] using select_gram v x x

end ModularTime.Gowdy.HistoryReader.Ticks
