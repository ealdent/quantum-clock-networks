import GowdyFock

/-! # Relative transformations of two squeezed vacuum states

Comparing states at two times involves the inverse of the first
transfer multiplied on the left of the second. Matrix order matters.
-/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product UV
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

def relative (M N : Step) : Step :=
  ⟨M.d*N.a-M.b*N.c,M.d*N.b-M.b*N.d,M.a*N.c-M.c*N.a,M.a*N.d-M.c*N.b⟩

theorem relative_det {M N : Step} (hm : M.det = 1) (hn : N.det = 1) :
    (relative M N).det = 1 := by
  rw [show (relative M N).det = M.det * N.det by unfold relative Step.det; ring,hm,hn,one_mul]

theorem relative_action {M : Step} (hm : M.det = 1) (N : Step) (q p : ℝ) :
    let D := relative M N
    M.top (D.top q p) (D.bot q p) = N.top q p ∧
      M.bot (D.top q p) (D.bot q p) = N.bot q p := by
  dsimp only [relative,Step.top,Step.bot]
  unfold Step.det at hm
  constructor
  · linear_combination (N.a*q+N.b*p)*hm
  · linear_combination (N.c*q+N.d*p)*hm

theorem relative_overlap (M N : Step) (hm : M.det = 1) (hn : N.det = 1) :
    ‖⟪U M hm vacuum,U N hn vacuum⟫_ℂ‖ = weight (relative M N) := by
  have hi : Weyl.Implements (relative M N) ((U N hn).trans (U M hm).symm) := by
    intro q p x
    apply (U M hm).injective
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
      covariance,(relative_action hm N q p).1,(relative_action hm N q p).2]
  have he := overlap_invariant _ (relative_det hm hn) _ hi
  rw [LinearIsometryEquiv.trans_apply,← (U M hm).inner_map_eq_flip] at he
  rw [weight,← he,Real.sqrt_sq (norm_nonneg _)]

variable {m n : ℕ → Step} {R S : Op Sector}

theorem relative_covariant (hm : ∀ i, (m i).det = 1) (hr : Covariant m R)
    (hs : Covariant n S) :
    Covariant (fun i => relative (m i) (n i)) (S.trans R.symm) := by
  intro i q p x
  apply R.injective
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    hr i,hs i,(relative_action (hm i) (n i) q p).1,(relative_action (hm i) (n i) q p).2]

theorem relative_sum (hm : ∀ i, (m i).det = 1) (hn : ∀ i, (n i).det = 1)
    (hr : Covariant m R) (hs : Covariant n S) :
    Summable (fun i => ‖(relative (m i) (n i)).beta‖^2) :=
  (criterion _ (fun i => relative_det (hm i) (hn i))).mp ⟨_,relative_covariant hm hr hs⟩

#print axioms relative_det
#print axioms relative_overlap
#print axioms relative_covariant
#print axioms relative_sum
end ADM.Gowdy.Fock
