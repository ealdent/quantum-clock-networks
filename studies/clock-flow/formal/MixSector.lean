import ClockFlow.MixFull
import ClockFlow.RelativeLocal

/-! Local data phases and the extensions of the specified devices
generate a group of joint operations conserving total charge. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
open RelativeCode
variable {L : Type*} [DecidableEq L] [Fintype L] {e : I → ℝ} {f : L → ℝ} {c : I → L}
  {C : Kit I} {U : Local I} {P : Local (L × I)} {z : ℂ}

inductive Sector (C : Kit I) (c : I → L) : Local (L × I) → Prop where
  | one : Sector C c 1
  | phase (i : I) {z : ℂ} : Complex.normSq z=1 → Sector C c (here L (mask i z))
  | device {U : Local I} : basic C U → Sector C c (RelativeCode.extend (pair c) U)
  | mul {P Q : Local (L × I)} : Sector C c P → Sector C c Q → Sector C c (P*Q)

theorem local_mask (c : I → L) (i : I) (z : ℂ) :
    here L (mask i z) * pair c = pair c * mask i z := by
  ext ⟨l,j⟩ k : 1
  rw [mask,mul_diagonal,Matrix.mul_apply]
  by_cases h : j=k
  · subst j
    by_cases n : l=c k <;> simp [pair,here,n,mul_ite]
  simp [pair,here,h,mul_ite]

theorem here_rev (L : Type*) [Fintype L] [DecidableEq L] (a : Reversible U) :
    Reversible (here L U) := by
  have p : (here L U)ᴴ * here L U = 1 := by
    ext ⟨l,i⟩ ⟨t,j⟩ : 1
    have w := congrArg (fun V : Local I => V i j) a.1
    by_cases n : l=t <;>
      simp [here,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,one_apply,n,Ne.symm] at w ⊢
    exact w
  exact ⟨p,Matrix.mul_eq_one_comm.mp p⟩

theorem Sector.physical (m : ∀ i, e i=f (c i)) (h : Sector C c P) :
    Reversible P ∧ Meter.Across (matchCharge e f) (matchCharge e f) P := by
  induction h with
  | one => exact ⟨rev_one,.one _⟩
  | phase i p =>
    refine ⟨here_rev _ (mask_unit _ p),accessible f ?_⟩
    intro j k w
    by_cases n : j=k
    · rw [n]
    exact False.elim (w (by simp [mask,n]))
  | device u =>
    have h : (Meter.energy (matchCharge e f)).IsHermitian := by
      ext i j : 1
      by_cases p : i=j <;> simp [Meter.energy,p,Ne.symm]
    exact ⟨extend_unitary (pair_iso c) u.unit,
      Meter.commute.mpr (conserve_extension h (fixed_charge m) _)⟩
  | mul _ _ a b => exact ⟨rev_mul a.1 b.1,a.2.mul b.2⟩

end ClockFlow.Mixing
