import TorusOccupationMoment
import TorusPacketObservables

/-! # Reading individual occupation numbers with bounded radial tests -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Charge

private theorem count_read (i : AllMode) (μ : AllOcc) :
    (μ.map (fun j => if i = j then (1:ℝ) else 0)).sum = (μ.count i : ℝ) := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons j μ ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases hij : i = j
    · subst j; simp [add_comm]
    · simp [hij]

/-- Husimi density of one occupation basis vector relative to the product Gaussian. -/
def density (μ : AllOcc) (z : Labels) : ℝ := ‖coeff μ z‖^2

theorem mass (μ : AllOcc) :
    Integrable (density μ) (law AllMode) ∧ (∫ z, density μ z ∂law AllMode) = 1 := by
  have ht := (memLp_two_iff_integrable_sq_norm
    (coeff_mem μ).aestronglyMeasurable).mp (coeff_mem μ)
  have hm := matrix_one μ μ
  simp only [matrix,Complex.ofReal_one,mul_one,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,integral_complex_ofReal,if_true] at hm
  exact ⟨by simpa only [Complex.norm_conj,density] using ht,
    Complex.ofReal_injective (hm.trans Complex.ofReal_one.symm)⟩

theorem density_raise (i : AllMode) (μ : AllOcc) (z : Labels) :
    ‖z i‖^2 * density μ z = ((μ.count i : ℝ) + 1) * density (i ::ₘ μ) z := by
  rw [density,density,← mul_pow,← norm_mul,← Occupation.coeff_raise,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

section Radial
variable {f : Labels → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C)
  (hi : ∀ w : AllMode → ℝ, Invariant w f)

include hf hb in
theorem integrable_test (μ : AllOcc) :
    Integrable (fun z => f z * density μ z) (law AllMode) := by
  have h := diagonal_integrable f hf hb (basis AllMode μ)
  rw [analyze_basis] at h
  apply h.congr
  filter_upwards [mode_ae μ] with z hz
  rw [hz,Complex.norm_conj,density]

include hi in
private theorem selection_eq {μ ν : AllOcc} (h : matrix f μ ν ≠ 0) : μ = ν := by
  apply Multiset.ext.mpr
  intro i
  have he := selection (hi (fun j => if i = j then 1 else 0)) h
  rw [count_read,count_read] at he
  exact_mod_cast he

include hf hb hi in
private theorem radial_apply (x : Space) (μ : AllOcc) :
    operator f hf hb x μ = x μ * (∫ z, f z * density μ z ∂law AllMode : ℝ) := by
  have h := (innerSL ℂ (basis AllMode μ)).hasSum
    ((operator f hf hb).hasSum ((basis AllMode).hasSum_repr x))
  rw [← basis_left]
  refine h.unique ((hasSum_ite_eq μ _).congr_fun fun ν => ?_)
  change ⟪basis AllMode μ,operator f hf hb (x ν • basis AllMode ν)⟫_ℂ = _
  rw [map_smul,inner_smul_right,operator_matrix]
  by_cases he : μ = ν
  · subst ν
    simp only [if_true]
    congr 1
    rw [matrix,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with z
    rw [density,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  · rw [show matrix f μ ν = 0 from by_contra (fun hn => he (selection_eq hi hn))]
    simp [Ne.symm he]

include hf hb hi in
/-- A bounded test invariant under all coordinate rotations sees exactly
the occupation mixture, including for states with infinite support. -/
theorem radial_mixture (x : Space) :
    HasSum (fun μ => ‖x μ‖^2 * ∫ z, f z * density μ z ∂law AllMode)
      (⟪x,operator f hf hb x⟫_ℂ).re := by
  refine (Complex.reCLM.hasSum (lp.hasSum_inner (𝕜:=ℂ) x
    (operator f hf hb x))).congr_fun fun μ => ?_
  change _ = (⟪x μ,operator f hf hb x μ⟫_ℂ).re
  rw [RCLike.inner_apply,radial_apply hf hb hi,mul_right_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]

end Radial

/-- Squared deviation of the radial intensity from its conditional mean,
divided by that mean. -/
def noise (i : AllMode) (μ : AllOcc) (z : Labels) :=
  (‖z i‖^2 - ((μ.count i : ℝ) + 1))^2 / ((μ.count i : ℝ) + 1)

private theorem noise_expand (i : AllMode) (μ : AllOcc) (z : Labels) :
    noise i μ z * density μ z =
      ((μ.count i : ℝ) + 2) * density (i ::ₘ i ::ₘ μ) z -
      (2 * ((μ.count i : ℝ) + 1)) * density (i ::ₘ μ) z +
      ((μ.count i : ℝ) + 1) * density μ z := by
  have ha := density_raise i μ z
  have hb := density_raise i (i ::ₘ μ) z
  rw [Multiset.count_cons_self,Nat.cast_add,Nat.cast_one] at hb
  unfold noise
  have hp : 0 < (μ.count i : ℝ) + 1 := by positivity
  field_simp
  linear_combination (‖z i‖^2 - 2 * ((μ.count i : ℝ) + 1)) * ha +
    ((μ.count i : ℝ) + 1) * hb

/-- The conditional variance equals the mean, uniformly in every other mode. -/
theorem noise_integral (i : AllMode) (μ : AllOcc) :
    Integrable (fun z => noise i μ z * density μ z) (law AllMode) ∧
    (∫ z, noise i μ z * density μ z ∂law AllMode) = 1 := by
  have h₀ := (mass μ).1.const_mul ((μ.count i : ℝ) + 1)
  have h₁ := (mass (i ::ₘ μ)).1.const_mul (2 * ((μ.count i : ℝ) + 1))
  have h₂ := (mass (i ::ₘ i ::ₘ μ)).1.const_mul ((μ.count i : ℝ) + 2)
  simp_rw [noise_expand]
  refine ⟨(h₂.sub h₁).add h₀,?_⟩
  have h₂₁ := h₂.sub h₁
  simp only [Pi.sub_def] at h₂₁
  rw [integral_add h₂₁ h₀,integral_sub h₂ h₁]
  simp only [integral_const_mul,(mass _).2]
  ring

#print axioms radial_mixture
#print axioms noise_integral

end Charge
end ADM.Quantum.AntiWick.Infinite.Packet
