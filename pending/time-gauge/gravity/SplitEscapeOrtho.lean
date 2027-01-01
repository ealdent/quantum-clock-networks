import SplitEscapeLadder

/-! # Asymptotic orthogonality at arbitrary fixed degree -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}

theorem triangle (h : GaussianMoments B V) (hs : Energy.Symmetric B)
    (u : Poly β κ) (k l m : ℕ) (hm : m+l ≤ k) :
    Tendsto (fun j => gram (rung (B j) V u k) (((B j)^m) (rung (B j) V u l))) atTop
      (𝓝 (G V k (m+l) * gram u u)) := by
  induction l using Nat.twoStepInduction generalizing m with
  | zero => exact mixed h hs u k m
  | one =>
    refine (mixed h hs u k (m+1)).congr' (Eventually.of_forall fun j => ?_)
    simp only [pow_succ,Module.End.mul_apply,rung]
  | more l ih ih' =>
    have he := (ih' (m+1) (by omega)).sub ((ih m (by omega)).const_mul (coeff V l))
    rw [G_zero V (show m+l < k by omega),zero_mul,mul_zero,sub_zero,
      show m+1+(l+1)=m+(l+2) by omega] at he
    refine he.congr' (Eventually.of_forall fun j => ?_)
    simp only [rung,map_sub,map_smul,right_sub,gram_smul_right,pow_succ,Module.End.mul_apply]

theorem ortho (h : GaussianMoments B V) (hs : Energy.Symmetric B)
    (u : Poly β κ) (k l : ℕ) :
    Tendsto (fun j => gram (rung (B j) V u k) (rung (B j) V u l)) atTop
      (𝓝 (if k=l then (Hermite.weight V k:ℂ) * gram u u else 0)) := by
  by_cases he : k=l
  · subst l
    simpa only [pow_zero,Module.End.one_apply,zero_add,G_diag,↓reduceIte] using
      triangle h hs u k k 0 (by omega)
  rw [if_neg he]
  rcases lt_or_gt_of_ne he with hl|hl
  · have hv := triangle h hs u l k 0 (by omega)
    simp only [pow_zero,Module.End.one_apply,zero_add,G_zero V hl,zero_mul] at hv
    simpa only [Function.comp_def,gram_symm,map_zero] using
      (Complex.continuous_conj.tendsto _).comp hv
  · simpa only [pow_zero,Module.End.one_apply,zero_add,G_zero V hl,zero_mul] using
      triangle h hs u k l 0 (by omega)

#print axioms triangle
#print axioms ortho

end ADM.Split.Escape
