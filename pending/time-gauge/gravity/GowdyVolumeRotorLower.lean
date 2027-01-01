import GowdyVolumeRotorGap
import GowdyVolumeRotorNoise
import GowdyVolumeRotorMotion

/-! # Scalar-subtracted noise on the normalized physical state

The spatial constant wave belongs to the cyclic fixed space. The
bound applies inside that space and allows every complex subtraction.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph VolumeProp Real
open scoped InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def spread (B : Model E) (b : ℝ) (x : E) := ‖reject x (B.C b x)‖

theorem ham_spread (B : Model E) (b k : ℝ) {x : E} (hP : B.P b x = 0) (z : ℂ) :
    spread B b x / |k| ≤ ‖ham B k b x - z • x‖ := by
  rw [ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hP,zero_add,
    ← Complex.coe_smul,Complex.ofReal_inv,spread,← inv_mul_eq_div]
  have h := project_best x ((k:ℂ)⁻¹ • B.C b x) z
  refine le_trans (le_of_eq ?_) h
  rw [map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    project_eq,reject]

variable {N m : ℕ} [NeZero N] [NeZero m] {δ : ℝ}
variable (η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "D" => regulator N m δ η hbar
local notation "w" => flat N m δ η hbar
local notation "v" => ready N m δ η hbar

theorem flat_link (z : ℂ) :
    LinkState δ η b z (((D).C b w - z • w : fixed A) : Space N m) := by
  intro c
  change (((physical A).C b w : Space N m) c - z * 1) = _
  rw [physical_C_flat,mul_one]

theorem ready_residual (hN : 3 ≤ N) (hδ : 0 ≤ δ) (z : ℂ) :
    noise N m η ≤ ‖(D).C b v - z • v‖ := by
  have hn := (flat_link (N := N) (m := m) (δ := δ) η hbar b z).noise_lower hN hδ
  change noise N m η * ‖w‖ ≤ ‖(D).C b w - z • w‖ at hn
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (flat_ne (N := N) (m := m) δ η hbar))).mp
  have hc : ‖(‖w‖ : ℂ)‖ = ‖w‖ := by simp
  rw [mul_comm ‖(D).C b v - z • v‖,← hc,← norm_smul,smul_sub,← map_smul,
    smul_comm _ z,ready,unitVector_smul,hc]
  exact hn

theorem ready_spread (hN : 3 ≤ N) (hδ : 0 ≤ δ) :
    noise N m η ≤ spread D b v :=
  ready_residual η hbar b hN hδ _

theorem ready_ham (hN : 3 ≤ N) (hδ : 0 ≤ δ) (k : ℝ) (z : ℂ) :
    noise N m η / |k| ≤ ‖ham D k b v - z • v‖ :=
  (div_le_div_of_nonneg_right (ready_spread η hbar b hN hδ) (abs_nonneg k)).trans
    (ham_spread D b k (ready_P N m δ η hbar b) z)


#print axioms spread
#print axioms ham_spread
#print axioms flat_link
#print axioms ready_residual
#print axioms ready_spread
#print axioms ready_ham
end ADM.Gowdy.VolumeRotor
