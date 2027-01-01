import GowdyVolumeUVSumBase
import GowdyProductLocal

/-! # Exact scalar translation of every uncorrected finite-mode cutoff -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

section Finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (h : Vacuum E) (U : ℕ → Op E)

theorem cutoff_empty (x : Space h) : cutoff h U 0 x = x := by
  have e : cutoff h U 0 = LinearIsometryEquiv.refl ℂ (Space h) := by
    apply Product.ket_ext
    intro f
    rw [Product.cutoff_ket,LinearIsometryEquiv.coe_refl,id_eq]
    apply congrArg Product.ket
    apply Subtype.ext
    funext i
    simp [Product.change_apply]
  rw [e]; rfl

theorem cutoff_succ (J : ℕ) (x : Space h) :
    cutoff h U (J+1) x = Product.site h J (U J) (cutoff h U J x) := by
  have e : cutoff h U (J+1) = (cutoff h U J).trans (Product.site h J (U J)) := by
    apply Product.ket_ext
    intro f
    rw [LinearIsometryEquiv.trans_apply,Product.cutoff_ket,Product.cutoff_ket,Product.site_ket]
    apply congrArg Product.ket
    apply Subtype.ext
    funext i
    by_cases hi : i = J
    · subst i; simp [Product.change_apply]
    simp [Product.change_apply,Finset.range_add_one,hi]
  rw [e]; rfl

theorem cutoff_vacuum (J : ℕ) :
    ⟪Product.ket (Product.reference h),cutoff h U J (Product.ket (Product.reference h))⟫_ℂ =
      ∏ n ∈ Finset.range J, ⟪h.val,U n h.val⟫_ℂ := by
  rw [Product.cutoff_ket, Product.inner_ket _ _ (N := J) (fun _ _ => rfl)]
  · apply Finset.prod_congr rfl
    intro n hn
    rw [Product.change_apply,if_pos hn]; rfl
  · intro i hi
    rw [Product.change_apply,if_neg (show i ∉ Finset.range J by simp [hi])]; rfl

end Finite

theorem cutoff_drift {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (J : ℕ) (x : Radiation) :
    cutoff ground (bare k a b) J x =
      phase (k * (delta a b * «partial» J)) • cutoff ground (dressed k a b) J x := by
  induction J with
  | zero => simp [cutoff_empty,«partial»,phase_zero]
  | succ J ih =>
    have hs (y : Oscillator) :
        bare k a b J y = phase (theta (omega k J) a b) • dressed k a b J y := by
      rw [dressed,phased_apply,smul_smul,← phase_add,add_neg_cancel,phase_zero,one_smul]
    rw [cutoff_succ,cutoff_succ,ih,map_smul,Product.site_smul ground J _ _ _ hs,
      smul_smul,← phase_add,theta_omega hk,«partial»,«partial»,Finset.sum_range_succ,
      mul_add,mul_add]

#print axioms cutoff_empty
#print axioms cutoff_succ
#print axioms cutoff_vacuum
#print axioms cutoff_drift

end ADM.Gowdy.VolumeUV
