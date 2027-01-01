import TorusPacketCoherent

/-! # Lower comparison of exact physical projection probabilities

A single finite occupation witness is evaluated inside the original infinite
coherent state. The only exponential factor is the missing total intensity.
-/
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
variable {α : Labels}

def label (α : Labels) (h : ℝ) := (Real.sqrt h)⁻¹ • α

theorem label_sum (ha : SquareSummable α) (h : ℝ) : SquareSummable (label α h) := by
  unfold SquareSummable label
  simp only [Pi.smul_apply,norm_smul,mul_pow]
  exact ha.mul_left _

theorem label_power (α : Labels) {h : ℝ} (hh : 0 < h) :
    power (label α h) = power α / h := by
  simp only [power,label,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt hh.le,tsum_mul_left,div_eq_inv_mul]

def original (α : Labels) (ha : SquareSummable α) (h : ℝ) :=
  vector (label α h) (label_sum ha h)

def success (α : Labels) (ha : SquareSummable α) (h : ℝ) :=
  ‖Ray.onto (original α ha h)‖^2

def packet (α : Labels) (ha : SquareSummable α) (h : ℝ) :=
  Ray.prepared (original α ha h)

theorem success_le (ha : SquareSummable α) (h : ℝ) : success α ha h ≤ 1 := by
  have hx := (neutral.norm_orthogonalProjection_apply_le (original α ha h)).trans
    (unit (label_sum ha h)).le
  exact pow_le_one₀ (norm_nonneg _) hx

theorem success_ge (ha : SquareSummable α) (h : ℝ) (μ : AllOcc) (hμ : momentum μ = 0) :
    ‖original α ha h μ‖^2 ≤ success α ha h := by
  have he : ⟪ket μ hμ,Ray.onto (original α ha h)⟫_ℂ = original α ha h μ := by
    rw [Ray.onto,Submodule.inner_orthogonalProjection_eq_of_mem_left]
    exact basis_left _ _
  have hh := norm_inner_le_norm (𝕜:=ℂ) (ket μ hμ) (Ray.onto (original α ha h))
  rw [he,ket_unit,one_mul] at hh
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

theorem success_pos (ha : SquareSummable α) (h : ℝ) : 0 < success α ha h := by
  refine lt_of_lt_of_le ?_ (success_ge ha h 0 rfl)
  rw [original,vector_coeff]
  simp [coeff,factorials,Bargmann.mono]

theorem packet_unit (ha : SquareSummable α) (h : ℝ) : ‖packet α ha h‖ = 1 :=
  Ray.prepared_unit _ (inv_mul_cancel₀ (success_pos ha h).ne').ge

theorem coeff_mono {x y : Mode S → ℂ} (hxy : ∀ i, ‖x i‖ ≤ ‖y i‖) (μ : Occ S) :
    ‖coeff μ x‖ ≤ ‖coeff μ y‖ := by
  have hm : ‖Bargmann.mono μ x‖ ≤ ‖Bargmann.mono μ y‖ := by
    induction μ using Multiset.induction_on with
    | empty => exact le_rfl
    | cons i μ ih =>
      rw [Bargmann.mono_cons,Bargmann.mono_cons,norm_mul,norm_mul]
      exact mul_le_mul (hxy i) ih (norm_nonneg _) (norm_nonneg _)
  rw [coeff,coeff,norm_div,norm_div]
  exact div_le_div_of_nonneg_right hm (norm_nonneg _)

theorem finite_energy (z : Mode S → ℂ) {h : ℝ} (hh : 0 < h) :
    (∑ i, ‖center z h i‖^2) = (∑ i, ‖z i‖^2) / h := by
  simp only [center,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt hh.le,← Finset.mul_sum,div_eq_inv_mul]

theorem coefficient_sq (ha : SquareSummable α) {h : ℝ} (hh : 0 < h) (μ : AllOcc) :
    ‖original α ha h μ‖^2 = Real.exp (-(power α/h)) * ‖coeff μ (label α h)‖^2 := by
  rw [original,vector_coeff,label_power α hh,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Real.exp_add,add_halves]

theorem compare (ha : SquareSummable α) {z : Mode S → ℂ}
    (hz : ∀ i, ‖z i‖^2 ≤ ‖α (embed S i)‖^2) {h : ℝ} (hh : 0 < h)
    {μ : Occ S} (hμ : TorusQuantum.momentum μ = 0) :
    ‖coherent (center z h) μ‖^2 ≤
      Real.exp ((power α - ∑ i, ‖z i‖^2)/h) * success α ha h := by
  have hb : ∀ i, ‖center z h i‖ ≤ ‖(label α h ∘ embed S) i‖ := by
    intro i
    simp only [Function.comp_apply,label,center,Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hz i)) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (success_ge ha h (μ.map (embed S)) (by rw [momentum_embed,hμ])) (Real.exp_pos _).le)
  rw [coefficient_sq ha hh,coeff_embed,← mul_assoc,← Real.exp_add,
    coherent_apply,phi,← coeff_finite,finite_energy z hh,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Real.exp_add,add_halves,
    show (power α - ∑ i, ‖z i‖^2)/h + -(power α/h) = -((∑ i, ‖z i‖^2)/h) by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (coeff_mono hb μ) _)
    (Real.exp_pos _).le

#print axioms success_pos
#print axioms packet_unit
#print axioms compare

end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
