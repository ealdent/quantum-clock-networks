import TorusHelix
import TorusComplementChart

/-! # A cosine perturbation with a quadratic longitudinal correction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Helix (constField eval_constField)

def wave (p : ℝ) : R := p • cs 0
def mass (p : ℝ) : ℝ := p^2/2
def offset (p : ℝ) : R := mass p • (sn 0 * cs 0)
def factor (p : ℝ) : ℝ := 6 / (6 + mass p)
def node : Point := (Real.pi/2) • axis 0

@[simp] theorem wave_eval (p : ℝ) (x : Point) :
    eval x (wave p) = p * Real.cos (x 0) := by rw [wave,map_smul,smul_eq_mul,cs_eval]

@[simp] theorem wave_zero (p : ℝ) : eval 0 (wave p) = p := by simp
@[simp] theorem wave_node (p : ℝ) : eval node (wave p) = 0 := by simp [node,axis]

theorem wave_le (p : ℝ) (x : Point) : |eval x (wave p)| ≤ |p| := by
  rw [wave_eval,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem mass_nonneg (p : ℝ) : 0 ≤ mass p := by unfold mass; positivity
theorem mass_pos (hp : p ≠ 0) : 0 < mass p := by unfold mass; positivity
theorem denom_pos (p : ℝ) : 0 < 6 + mass p := by linarith [mass_nonneg p]
theorem factor_pos (p : ℝ) : 0 < factor p := div_pos (by norm_num) (denom_pos p)
theorem factor_lt (hp : p ≠ 0) : factor p < 1 :=
  (div_lt_one (denom_pos p)).mpr (lt_add_of_pos_right _ (mass_pos hp))

theorem factor_eq (p : ℝ) : factor p * (6 + mass p) = 6 :=
  div_mul_cancel₀ _ (denom_pos p).ne'

theorem wave_transverse (p : ℝ) {i : I} (hi : i ≠ 0) : chart.d i (wave p) = 0 := by
  rw [wave,Derivation.map_smul,d_cs,if_neg hi,smul_zero]

theorem offset_d (p : ℝ) :
    chart.d 0 (offset p) = wave p ^ 2 - constField (mass p) := by
  rw [offset,Derivation.map_smul,Derivation.leibniz,d_sn,d_cs,if_pos rfl,if_pos rfl]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_add,map_sub,map_mul,map_neg,map_pow,
    cs_eval,sn_eval,wave_eval,eval_constField,mass]
  linear_combination -(p^2/2) * Real.sin_sq_add_cos_sq (x 0)

theorem offset_transverse (p : ℝ) {i : I} (hi : i ≠ 0) : chart.d i (offset p) = 0 := by
  rw [offset,Derivation.map_smul,Derivation.leibniz,d_sn,d_cs,if_neg hi,if_neg hi]
  simp

theorem wave_mass (p : ℝ) : avg (wave p ^2) = mass p := by
  have h := stokes 0 (offset p)
  rw [offset_d,map_sub,Helix.mean_const,sub_eq_zero] at h
  exact h

theorem offset_mean (p : ℝ) : avg (offset p) = 0 := by
  have h := stokes 0 (sn 0 * sn 0)
  rw [Derivation.leibniz,d_sn,if_pos rfl,smul_eq_mul,map_add] at h
  rw [offset,map_smul,show avg (sn 0 * cs 0) = 0 by linarith,smul_zero]

theorem offset_ne (hp : p ≠ 0) : offset p ≠ 0 := by
  intro h
  have e := congrArg (eval node) (offset_d p)
  rw [h,map_zero,map_zero,map_sub,map_pow,wave_node,eval_constField] at e
  linarith [mass_pos hp]

#print axioms wave_mass
#print axioms offset_ne

end ADM.Quantum.TorusAtlas.Stripe
