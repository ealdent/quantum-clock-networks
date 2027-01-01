import GowdySingleCap

/-! # A normalized finite superposition with a hard per-harmonic limit -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical

theorem vacuum_ring {r : ℝ} (hr : 1 ≤ r) : ⟪vacuum₂,ringState r⟫_ℂ ≠ 0 := by
  rw [←Circular.state_vacuum,ring_coefficient,Circular.state_vacuum,
    ←coherent_origin,coherent_gram]
  have hp := radial_pos hr
  have ht := Beam.circumference_pos
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'))
    (Complex.ofReal_ne_zero.mpr ht.ne')) (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))

theorem cap_nonzero (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) : cap S r ≠ 0 := by
  have he : Occupation.empty ∈ block S r := by
    intro i
    simpa [Occupation.empty,Circular.count] using sq_nonneg r
  have hs : ⟪fixedBasis Occupation.empty,cap S r⟫_ℂ ≠ 0 := by
    rw [cap_inner,if_pos he,fixedBasis_apply,empty_ket]
    let f := reference Position₂.h
    let g := rings S r
    let K := max (level f) (level g)
    change ⟪ket f,ket g⟫_ℂ ≠ 0
    rw [inner_ket f g (N:=K)
      (fun j h => after_level f j (le_trans (le_max_left _ _) h))
      (fun j h => after_level g j (le_trans (le_max_right _ _) h))]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    change ⟪vacuum₂,(rings S r).val j⟫_ℂ ≠ 0
    by_cases hj : j ∈ S
    · rw [active hj]
      exact vacuum_ring hr
    rw [inactive hj,inner_self_eq_norm_sq_to_K,vacuum₂_norm]
    norm_num
  intro h
  exact hs (by rw [h,inner_zero_right])

/-- A finite linear combination of balanced number states. -/
def finiteInput (S : Finset ℕ) (r : ℝ) : fixed :=
  (‖cap S r‖⁻¹:ℝ) • cap S r

theorem finiteInput_unit (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ‖finiteInput S r‖ = 1 := by
  rw [finiteInput,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cap_nonzero S hr))

theorem finiteInput_mem (S : Finset ℕ) (r : ℝ) :
    finiteInput S r ∈ Submodule.span ℂ (fixedBasis '' block S r) := by
  rw [finiteInput,←Complex.coe_smul]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro w hw
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,(Set.Finite.mem_toFinset _).mp hw,rfl⟩)

theorem finiteInput_support {S : Finset ℕ} {r : ℝ} {w : Balanced}
    (hw : ⟪fixedBasis w,finiteInput S r⟫_ℂ ≠ 0) : w ∈ block S r := by
  by_contra h
  apply hw
  rw [finiteInput,←Complex.coe_smul,inner_smul_right,cap_inner,if_neg h,mul_zero]

theorem finiteInput_error (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ‖finiteInput S r - prepared S r‖^2 ≤ 16*S.card/r^2 := by
  have hp : ‖cap S r‖ ≠ 0 := norm_ne_zero_iff.mpr (cap_nonzero S hr)
  have h : ‖finiteInput S r - cap S r‖ ≤ ‖prepared S r - cap S r‖ := by
    have he : finiteInput S r - cap S r = (‖cap S r‖⁻¹-1:ℝ) • cap S r := by
      rw [sub_smul,one_smul,finiteInput]
    rw [he,norm_smul,Real.norm_eq_abs]
    conv_lhs => rhs; rw [← abs_of_nonneg (norm_nonneg (cap S r))]
    rw [←abs_mul,sub_mul,inv_mul_cancel₀ hp,one_mul]
    simpa only [prepared_unit S hr] using abs_norm_sub_norm_le (prepared S r) (cap S r)
  have ht := norm_sub_le_norm_sub_add_norm_sub (finiteInput S r) (cap S r) (prepared S r)
  rw [norm_sub_rev (cap S r)] at ht
  have hl := pow_le_pow_left₀ (norm_nonneg _) (ht.trans (add_le_add h le_rfl)) 2
  rw [show 16*(S.card:ℝ)/r^2 = 4 * (4*S.card/r^2) by ring]
  linarith only [hl,cap_error S hr]

#print axioms finiteInput_unit
#print axioms finiteInput_mem
#print axioms finiteInput_error

end ADM.Gowdy.Single
