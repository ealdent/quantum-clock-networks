import ClockFlow.ControlSelected
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Represent a Hermitian matrix by the real part of one
unitary without breaking any of its commutation symmetries. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

def radius (A : Operator I) := ‖A‖*‖(1:Operator I)‖+1

def liftPoint (m : ℝ) (z : ℂ) : ℂ := ⟨z.re/m,Real.sqrt (1-(z.re/m)^2)⟩

theorem on_circle {m : ℝ} (p : 0 < m) {z : ℂ} (h : ‖z‖ ≤ m) :
    star (liftPoint m z) * liftPoint m z=1 := by
  have r : |z.re/m| ≤ 1 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
    exact (Complex.abs_re_le_norm z).trans h
  have b : 0 ≤ 1-(z.re/m)^2 := by nlinarith [sq_abs (z.re/m),abs_nonneg (z.re/m)]
  have n : Complex.normSq (liftPoint m z)=1 := by
    rw [liftPoint,Complex.normSq_mk,← sq,← sq,Real.sq_sqrt b]
    ring
  rw [← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self,n,Complex.ofReal_one]

theorem lift_sum {m : ℝ} (p : 0<m) {z : ℂ} (e : (z.re:ℂ)=z) :
    (m/2:ℂ) * (liftPoint m z + star (liftPoint m z)) = z := by
  rw [← starRingEnd_apply,Complex.add_conj]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  change (m/2:ℂ) * (2 * ((z.re/m:ℝ):ℂ)) = z
  rw [Complex.ofReal_div,e]
  have n := Complex.ofReal_ne_zero.mpr p.ne'
  field_simp

theorem radius_pos (A : Operator I) : 0 < radius A := by unfold radius; positivity

theorem lift_unit (a : A.IsHermitian) :
    cfc (liftPoint (radius A)) A ∈ unitary (Operator I) := by
  let f := liftPoint (radius A)
  have s : Set.EqOn (fun z => star (f z)*f z) 1 (spectrum ℂ A) := by
    intro z h
    exact on_circle (radius_pos A) ((spectrum.norm_le_norm_mul_of_mem h).trans
      (le_add_of_nonneg_right zero_le_one))
  have k : (cfc f A)ᴴ * cfc f A = 1 := by
    change star (cfc f A) * cfc f A = 1
    rw [← cfc_star,← cfc_mul _ _ A (A.finite_spectrum.continuousOn _)
      (A.finite_spectrum.continuousOn _),cfc_congr s,
      cfc_one ℂ A (show IsSelfAdjoint A from a).isStarNormal]
  exact unitary.mem_iff.mpr ⟨k,Matrix.mul_eq_one_comm.mp k⟩

end ClockFlow.Conserving
