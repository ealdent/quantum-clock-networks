import HalfUnitaryControl
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # The nonreal range criterion for the field multiplier
Every nonreal shift of the polynomial multiplier has dense range.
The argument tests a possible orthogonal vector on entire phase orbits.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

def shifted (f : R) (z : ℂ) : P →ₗ[ℂ] Space :=
  embed.comp (LinearMap.mul ℂ P (field f)) - z • embed

theorem shifted_apply (f : R) (z : ℂ) (p : P) :
    shifted f z p = embed (field f * p) - z • embed p := rfl

private theorem coefficient_sum (z : ℂ) : HasSum (coefficient z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.exp_series_hasSum_exp' z).congr_fun fun n => ?_
  rw [coefficient,smul_eq_mul,div_eq_mul_inv,mul_comm]

variable {f : R} {z : ℂ} {y : Space}

private theorem orbit_weak (h : ∀ p, ⟪y,embed (field f * p)⟫_ℂ = z * ⟪y,embed p⟫_ℂ)
    (p : P) (t : ℝ) :
    ⟪y,U (t • f) (embed p)⟫_ℂ = Complex.exp (t*(-Complex.I)*z) * ⟪y,embed p⟫_ℂ := by
  have e (n : ℕ) : ⟪y,embed (field f ^ n * p)⟫_ℂ = z^n * ⟪y,embed p⟫_ℂ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,h,ih,pow_succ',mul_assoc]
  refine ((U_series f t p).mapL (innerSL ℂ y)).unique ?_
  refine ((coefficient_sum (t*(-Complex.I)*z)).mul_right _).congr_fun fun n => ?_
  rw [innerSL_apply,term,inner_smul_right,e,coefficient,coefficient,mul_pow]
  ring

theorem no_defect (hz : z.im ≠ 0)
    (h : ∀ p, ⟪y,embed (field f * p)⟫_ℂ = z * ⟪y,embed p⟫_ℂ) : y = 0 := by
  apply test_ext
  intro p
  rw [inner_zero_right,← inner_conj_symm]
  suffices e : ⟪y,embed p⟫_ℂ = 0 by rw [e,map_zero]
  by_contra hn
  let a := ‖⟪y,embed p⟫_ℂ‖
  let b := ‖y‖ * ‖embed p‖
  let t := b / a / z.im
  have ha : 0 < a := norm_pos_iff.mpr hn
  have e : ((t:ℂ)*(-Complex.I)*z).re = b/a := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    unfold t
    field_simp
    ring
  have k := norm_inner_le_norm (𝕜:=ℂ) y (U (t • f) (embed p))
  rw [orbit_weak h,norm_mul,Complex.norm_exp,e,LinearIsometryEquiv.norm_map] at k
  change Real.exp (b/a) * a ≤ b at k
  have l := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b/a)) ha.le).trans k
  rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at l
  linarith

theorem shifted_dense (f : R) {z : ℂ} (hz : z.im ≠ 0) : DenseRange (shifted f z) := by
  let K := LinearMap.range (shifted f z)
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    refine no_defect (f:=f) hz ?_
    intro p
    have h := (K.mem_orthogonal' y).mp hy (shifted f z p) ⟨p,rfl⟩
    rwa [shifted_apply,inner_sub_right,inner_smul_right,sub_eq_zero] at h
  intro x
  change x ∈ closure (K : Set Space)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,he,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

#print axioms no_defect
#print axioms shifted_dense
end ADM.Quantum.HalfFock
