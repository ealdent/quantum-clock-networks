import SliceWeylLiftFlow

/-! # Energy on the strong differentiability domain of the relative group -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

theorem move_energy (ω : Occ → ℝ) (v : ↥(GroupLaw.domain (move ω))) (μ : Occ) :
    incl (GroupLaw.energy (move ω) v) μ = (ω μ : ℂ) * incl v.val μ := by
  have hd := ((incl.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    0 (GroupLaw.domain_deriv v)
  change HasDerivAt (fun t => incl (move ω t v.val))
    (incl (GroupLaw.velocity (move ω) v)) 0 at hd
  have h := (hasDerivAt_const (0:ℝ) (Quantum.AntiWick.basis Momentum μ)).inner ℂ hd
  simp only [Quantum.AntiWick.basis_left,inner_zero_left,add_zero,move_entry] at h
  have h' := (((((hasDerivAt_id' (0:ℝ)).const_mul (ω μ)).neg.ofReal_comp).mul_const
    Complex.I).cexp).mul_const (incl v.val μ)
  have he := h.unique h'
  simp only [Pi.neg_apply,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul,mul_one,Complex.ofReal_neg] at he
  rw [GroupLaw.energy_eq,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he]
  linear_combination -(ω μ:ℂ) * incl v.val μ * Complex.I_mul_I

theorem move_energy_sum (ω : Occ → ℝ) (v : ↥(GroupLaw.domain (move ω))) :
    HasSum (fun μ => ω μ * ‖incl v.val μ‖^2) (⟪v.val, GroupLaw.energy (move ω) v⟫_ℂ).re := by
  have h := (lp.hasSum_inner (𝕜:=ℂ) (incl v.val) (incl (GroupLaw.energy (move ω) v))).mapL
    Complex.reCLM
  rw [incl.inner_map_map] at h
  refine h.congr_fun fun μ => ?_
  rw [move_energy,RCLike.inner_apply,mul_assoc,mul_comm (incl v.val μ),Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_mul]
  rfl

theorem dynamics_energy (E : ℕ → Occ → Occ) (R : ℕ)
    (v : ↥(GroupLaw.domain (dynamics E R))) (μ : Occ) :
    incl (GroupLaw.energy (dynamics E R) v) μ =
      ((total (E R μ) - 6*(R:ℝ) : ℝ):ℂ) * incl v.val μ :=
  move_energy (relative E R) v μ

theorem dynamics_lower {E : ℕ → Occ → Occ} {R : ℕ}
    (he : ∀ μ, 6*(R:ℝ) ≤ total (E R μ)) : GroupLaw.Lower (dynamics E R) 0 := by
  intro v
  rw [zero_mul]
  exact (move_energy_sum (relative E R) v).nonneg fun μ =>
    mul_nonneg (sub_nonneg.mpr (he μ)) (sq_nonneg _)

theorem dynamics_above {E : ℕ → Occ → Occ} {R : ℕ}
    (he : ∀ μ, total μ ≤ relative E R μ) (v : ↥(GroupLaw.domain (dynamics E R))) :
    ∃ r : ℝ, HasSum (fun μ => total μ * ‖incl v.val μ‖^2) r ∧
      r ≤ (⟪v.val,GroupLaw.energy (dynamics E R) v⟫_ℂ).re := by
  have hs := move_energy_sum (relative E R) v
  have hb (μ : Occ) : total μ * ‖incl v.val μ‖^2 ≤ relative E R μ * ‖incl v.val μ‖^2 :=
    mul_le_mul_of_nonneg_right (he μ) (sq_nonneg _)
  have ht := Summable.of_nonneg_of_le (fun μ => mul_nonneg (total_nonneg μ) (sq_nonneg _))
    hb hs.summable
  exact ⟨_,ht.hasSum,hasSum_le hb ht.hasSum hs⟩

#print axioms move_energy
#print axioms move_energy_sum
#print axioms dynamics_energy
#print axioms dynamics_lower
#print axioms dynamics_above
end ADM.Slice.Tidal.Fock.Lift
