import ClockFlow.ReflectionPair

/-! Exact identities for the finite best response and the residual
of the infinite one-sided prediction problem. -/
noncomputable section
namespace ClockFlow.Prediction
open Real Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem perpendicular {S : Set E} {x : E} (p : ∀ u ∈ S, inner ℝ x u = 0) :
    x ∈ (span ℝ S)ᗮ := by
  rw [mem_orthogonal']
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu => exact p u hu
  | zero => rw [inner_zero_right]
  | add u v _ _ h k => rw [inner_add_right,h,k,add_zero]
  | smul c u _ h => rw [real_inner_smul_right,h,mul_zero]

theorem project (S : Submodule ℝ E) {u : E} (h : u ∈ Sᗮ) (v : E) :
    inner ℝ u (Sᗮ.starProjection v) = inner ℝ u v := by
  have w : inner ℝ u (v-Sᗮ.starProjection v) = 0 :=
    (Sᗮ.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal v) u h
  rw [inner_sub_right,sub_eq_zero] at w
  exact w.symm

namespace Mirror
variable {q : ℝ} (H : Mirror E ι q)

theorem keep (i : ι) : H.rest i ∈ H.constraintsᗮ := by
  rw [rest,starProjection_apply]
  exact Subtype.property _

theorem fixed (i : ι) (n : ℕ) : H.reflect n (H.rest i) ∈ (H.tests n)ᗮ := by
  apply perpendicular
  rintro u ⟨j,k,h,rfl⟩
  rw [relation,inner_sub_right,real_inner_smul_right,H.self,H.packet n i j k (by omega),
    seed,real_inner_smul_right,H.self,H.packet _ _ _ _ (Nat.zero_le _),weight,weight,
    pow_zero,Nat.sub_zero]
  have p := H.pos
  field_simp
  ring

theorem pairing (i j : ι) (n : ℕ) : inner ℝ (H.reflect n (H.rest i)) (H.best n j) =
    2*inner ℝ (H.rest i) (H.rest j) := by
  rw [best,project _ (H.fixed i n),seed,real_inner_smul_right,H.self,
    show H.rest j = H.constraintsᗮ.starProjection (H.v j 0) from rfl,project _ (H.keep i),H.packet _ _ _ _ (Nat.zero_le _),weight,pow_zero,Nat.sub_zero]
  have p := H.pos
  field_simp

theorem exact_fit (i : ι) (n : ℕ) (e : H.v i 0 = H.rest i) :
    (1+q^(2*n))*‖H.best n i‖^2 = 2*‖H.v i 0‖^2 := by
  have h : H.reflect n (H.rest i) = (1+q^(2*n)) • H.best n i := by
    rw [best,seed,e,map_smul,(starProjection_eq_self_iff.mpr (H.fixed i n))]
    have p := H.pos
    rw [smul_inv_smul₀ (by positivity)]
  have w := H.pairing i i n
  rw [h,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← e] at w
  exact w

theorem price (n : ℕ) (i : ι) : ‖H.best n i‖ ≤ 2*‖H.v i 0‖ := by
  apply (norm_starProjection_apply_le _ _).trans
  rw [seed,norm_smul,Real.norm_eq_abs]
  have p := H.pos
  rw [abs_of_pos (by positivity : 0 < (1+q^(2*n))⁻¹)]
  apply le_trans _ (H.bound n (H.v i 0))
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))

end Mirror
end ClockFlow.Prediction
