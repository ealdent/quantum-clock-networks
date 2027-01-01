import TorusPacketUniform

/-! # Exactly when a literal full coherent ket exists in this Fock representation -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Fixed

/-- A coherent ket with nonzero vacuum amplitude and the usual occupation
coefficients. Its global phase is arbitrary. -/
def Represents (α : Labels) (x : Space) : Prop :=
  ‖x‖ = 1 ∧ x 0 ≠ 0 ∧ ∀ μ, x μ = x 0 * coeff μ α

variable {α : Labels}

theorem represents (ha : SquareSummable α) : Represents α (vector α ha) := by
  have h0 : vector α ha 0 = ↑(Real.exp (-power α/2)) := by
    rw [vector_coeff]
    simp [coeff,factorials,Bargmann.mono]
  refine ⟨unit ha,?_,?_⟩
  · rw [h0]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  · intro μ
    rw [h0,vector_coeff]

theorem necessary {x : Space} (hx : Represents α x) : SquareSummable α := by
  have he (i : AllMode) : x {i} = x 0 * α i := by
    rw [hx.2.2]
    simp [coeff,factorials,Bargmann.mono]
  have hm : Summable (fun μ => ‖x μ‖^2) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  have hi : Function.Injective (fun i : AllMode => ({i} : AllOcc)) := by
    intro i j h
    simpa using h
  have hp : ‖x 0‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx.2.1)
  refine ((hm.comp_injective hi).div_const (‖x 0‖^2)).congr fun i => ?_
  simp only [Function.comp_apply,he,norm_mul,mul_pow]
  exact mul_div_cancel_left₀ _ hp

theorem representable_iff (α : Labels) : (∃ x, Represents α x) ↔ SquareSummable α :=
  ⟨fun ⟨_,hx⟩ => necessary hx,fun ha => ⟨_,represents ha⟩⟩

theorem planck_iff (α : Labels) {h : ℝ} (hh : 0 < h) :
    (∃ x, Represents (label α h) x) ↔ SquareSummable α := by
  rw [representable_iff]
  refine ⟨fun hl => ?_,fun ha => label_sum ha h⟩
  have ht := hl.mul_left h
  refine ht.congr fun i => ?_
  simp only [label,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt hh.le]
  exact mul_inv_cancel_left₀ hh.ne' _

#print axioms representable_iff
#print axioms planck_iff
end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
