import GowdyVolumeLimit
import GowdyVolumeSubtract

/-! # Time comparison for the maximal scalar subtraction

The quadratic form in log area is a sum of two nonnegative terms.
Only the second term has a time-dependent coefficient. This compares
the infima on the physical Hilbert space without choosing a continuous
branch of ground vectors. -/

noncomputable section
namespace ADM.Gowdy.VolumeFloor
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

section Lattice

open VolumeEnvelope (moving stationary moving_pos stationary_pos physical_energy)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) {a b : ℝ}

theorem form (t : ℝ) (x : fixed A) :
    (⟪x,(physical A).C t x⟫_ℂ).re =
      (⟪x.val,stationary A x.val⟫_ℂ).re +
        Real.exp (2*t) * (⟪x.val,moving A x.val⟫_ℂ).re := by
  have he : C A t = stationary A + Real.exp t ^ 2 • moving A := C_split A t
  rw [physical_energy,VolumeEnvelope.energy,he,ContinuousLinearMap.add_apply,inner_add_right,
    Complex.add_re,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,two_mul,Real.exp_add,sq]

theorem comparison (hab : a ≤ b) (x : fixed A) :
    (⟪x,(physical A).C a x⟫_ℂ).re ≤ (⟪x,(physical A).C b x⟫_ℂ).re ∧
    (⟪x,(physical A).C b x⟫_ℂ).re ≤ Real.exp (2*(b-a)) * (⟪x,(physical A).C a x⟫_ℂ).re := by
  rw [form,form]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (moving_pos A x))
  rw [mul_add,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show 2*(b-a)+2*a = 2*b by ring]
  exact add_le_add (le_mul_of_one_le_left (stationary_pos A x)
    (Real.one_le_exp_iff.mpr (by linarith))) le_rfl

variable [Nontrivial (fixed A)]

theorem ground_comparison (hab : a ≤ b) :
    ground (physical A) a ≤ ground (physical A) b ∧
    ground (physical A) b ≤ Real.exp (2*(b-a)) * ground (physical A) a := by
  constructor
  · exact (le_ground _ _ _).mpr fun x =>
      (ground_lower (physical A) a x).trans (comparison A hab x).1
  rw [mul_comm,← div_le_iff₀ (Real.exp_pos _),le_ground]
  intro x
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _)]
  exact (ground_lower (physical A) b x).trans (comparison A hab x).2

end Lattice

def rate (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar t : ℝ) : ℝ :=
  (rotorCut N m δ η hbar).amount t / (N:ℝ)^2

def scaled (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar t : ℝ) : ℝ :=
  (rotorCut N m δ η hbar).action 0 t / (N:ℝ)^2

section Rotor
variable (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) {a b : ℝ}

theorem rate_eq (t : ℝ) : rate N m δ η hbar t =
    ground (physical (lattice N m δ η hbar)) t / (N:ℝ)^2 := rfl

theorem rate_cont : Continuous (rate N m δ η hbar) :=
  (rotorCut N m δ η hbar).cont.div_const _

theorem scaled_eq (t : ℝ) :
    scaled N m δ η hbar t = ∫ a in (0:ℝ)..t, rate N m δ η hbar a := by
  unfold rate
  rw [intervalIntegral.integral_div]
  rfl

theorem scaled_derivative (t : ℝ) :
    HasDerivAt (scaled N m δ η hbar) (rate N m δ η hbar t) t :=
  ((rotorCut N m δ η hbar).action_deriv 0 t).div_const _

theorem rate_nonneg (t : ℝ) : 0 ≤ rate N m δ η hbar t := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  rw [rate_eq]
  exact div_nonneg (ground_nonneg _ _) (sq_nonneg _)

theorem rate_mono : Monotone (rate N m δ η hbar) := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  intro a b hab
  rw [rate_eq,rate_eq]
  exact div_le_div_of_nonneg_right (ground_comparison _ hab).1 (sq_nonneg _)

theorem rate_growth (hab : a ≤ b) :
    rate N m δ η hbar b ≤ Real.exp (2*(b-a)) * rate N m δ η hbar a := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  rw [rate_eq,rate_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ground_comparison _ hab).2 (sq_nonneg _)

theorem rate_upper (hδ : 0 < δ) (hη : 0 < η) (t : ℝ) :
    rate N m δ η hbar t ≤ cost hbar t := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h := (rotorCut N m δ η hbar).le t (state N m δ η hbar)
  rw [state_norm,one_pow,mul_one] at h
  exact (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    (h.trans (state_bound N m hbar t hδ hη))

end Rotor

#print axioms form
#print axioms comparison
#print axioms ground_comparison
#print axioms rate
#print axioms scaled
#print axioms rate_eq
#print axioms rate_cont
#print axioms scaled_eq
#print axioms scaled_derivative
#print axioms rate_nonneg
#print axioms rate_mono
#print axioms rate_growth
#print axioms rate_upper

end ADM.Gowdy.VolumeFloor
