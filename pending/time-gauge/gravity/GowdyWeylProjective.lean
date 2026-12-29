import GowdyWeylSchur

/-! # Phase uniqueness, inverse, and projective composition

A single phase times the chosen implementer accounts for every
one-mode unitary implementing the same linear canonical transformation.
The positive overlap convention respects inversion exactly.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

variable (M : Step) (h : M.det = 1)

def Implements (A : Unitary) : Prop :=
  ∀ q p f, A (W q p f) = W (M.top q p) (M.bot q p) (A f)

theorem unique_phase (A : Unitary) (hc : Implements M A) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, A f = c • U M h f := by
  let S := A.trans (U M h).symm
  have hs (q p : ℝ) (f : H) : S (W q p f) = W q p (S f) := by
    apply (U M h).injective
    change U M h ((U M h).symm (A (W q p f))) =
      U M h (W q p ((U M h).symm (A f)))
    rw [LinearIsometryEquiv.apply_symm_apply,covariance,
      LinearIsometryEquiv.apply_symm_apply,hc]
  obtain ⟨c,hn,he⟩ := schur S hs
  refine ⟨c,hn,fun f => ?_⟩
  have e : (U M h).symm (A f) = c • f := he f
  rw [← (U M h).apply_symm_apply (A f),e,map_smul]

include h in
theorem overlap_invariant (A : Unitary) (hc : Implements M A) :
    ‖⟪vacuum,A vacuum⟫_ℂ‖^2 = 1 / ‖M.alpha‖ := by
  obtain ⟨c,hn,he⟩ := unique_phase M h A hc
  rw [he,inner_smul_right,norm_mul,hn,one_mul,vacuum_overlap]

theorem fixed_phase (A : Unitary) (hc : Implements M A)
    (hv : ⟪vacuum,A vacuum⟫_ℂ = (Real.sqrt (1 / ‖M.alpha‖):ℂ)) :
    A = U M h := by
  obtain ⟨c,_,he⟩ := unique_phase M h A hc
  have hp := one_div_pos.mpr (alpha_pos M h)
  have hz := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [he,inner_smul_right,vacuum_positive] at hv
  have ho : c = 1 := mul_right_cancel₀ hz (hv.trans (one_mul _).symm)
  apply LinearIsometryEquiv.ext
  intro f
  rw [he,ho,one_smul]

theorem projective (N P : Step) (hn : N.det = 1) (hp : P.det = 1)
    (ht : ∀ q p, P.top q p = M.top (N.top q p) (N.bot q p))
    (hb : ∀ q p, P.bot q p = M.bot (N.top q p) (N.bot q p)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, U M h (U N hn f) = c • U P hp f := by
  apply unique_phase P hp ((U N hn).trans (U M h))
  intro q p f
  change U M h (U N hn (W q p f)) = W _ _ (U M h (U N hn f))
  rw [covariance,covariance,ht,hb]

include h in
theorem adj_det : M.adj.det = 1 := by
  rw [← h]
  simp only [Step.adj,Step.det]
  ring

theorem adjoint : (U M h).symm = U M.adj (adj_det M h) := by
  apply fixed_phase
  · intro q p f
    apply (U M h).injective
    rw [LinearIsometryEquiv.apply_symm_apply,covariance,
      LinearIsometryEquiv.apply_symm_apply,(preserve_inv M h q p).1,(preserve_inv M h q p).2]
  · have he : ‖M.adj.alpha‖ = ‖M.alpha‖ := by
      have ha : M.adj.alpha = (starRingEnd ℂ) M.alpha := by
        apply Complex.ext <;> simp [Step.adj,Step.alpha] <;> ring
      rw [ha,RCLike.norm_conj]
    rw [← (U M h).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
      ← inner_conj_symm,vacuum_positive,he,Complex.conj_ofReal]

#print axioms unique_phase
#print axioms fixed_phase
#print axioms overlap_invariant
#print axioms projective
#print axioms adjoint
end ADM.Gowdy.Weyl
