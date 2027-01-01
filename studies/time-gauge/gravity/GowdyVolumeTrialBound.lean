import GowdyVolumeTrialLocal

/-! # Uniform upper bound for the full interaction form

All four local squares are retained, including the exponential
weights. The spatial spacing cancels from the bound after summation. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrial
open VolumeGraph VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {m N : ℕ} [NeZero m] [NeZero N] {δ η : ℝ}

def cost (hbar b : ℝ) : ℝ :=
  (3*|hbar|)^2 + (Real.exp b * 4)^2 +
  (Real.exp b * (Real.exp 2 * (3*|hbar|)))^2 + (Real.exp 2 * 4)^2

theorem cost_pos (hbar b : ℝ) : 0 < cost hbar b := by
  unfold cost
  positivity

theorem cost_mono (hbar : ℝ) : Monotone (cost hbar) := by
  intro a b hab
  unfold cost
  have he := Real.exp_le_exp.mpr hab
  gcongr

variable (hbar b : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "x" => product N m δ η

theorem site_bound (hδ : 0 < δ) (hη : 0 < η) (i : ZMod N) :
    siteEnergy (A) b i (x) ≤ cost hbar b * (‖x‖ / spacing N)^2 := by
  have hp := p_bound (m:=m) (η:=η) hbar hδ i
  have hq := q_bound (m:=m) (δ:=δ) (η:=η) hbar i
  have hd := down_M_bound (m:=m) (δ:=δ) hbar hη i
  have hu := up_psi_bound (m:=m) (δ:=δ) (η:=η) hbar i
  rw [siteEnergy,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (add_le_add (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp 2)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hq (Real.exp_pos b).le) 2))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd (Real.exp_pos b).le) 2))
    (pow_le_pow_left₀ (norm_nonneg _) hu 2)).trans_eq ?_
  unfold cost
  ring

theorem product_bound (hδ : 0 < δ) (hη : 0 < η) :
    (⟪x,C (A) b (x)⟫_ℂ).re ≤ cost hbar b * (N:ℝ)^2 * ‖x‖^2 := by
  have hs := spacing_pos N
  rw [C_inner]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      site_bound (m:=m) (N:=N) hbar b hδ hη i)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have hc := spacing_cover N
  rw [ZMod.card] at hc
  rw [← hc]
  field_simp

#print axioms cost
#print axioms cost_pos
#print axioms cost_mono
#print axioms site_bound
#print axioms product_bound

end ADM.Gowdy.VolumeTrial
