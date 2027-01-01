import TorusStripeConstraints

/-! # Identification with the reconstructed momentum of the atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Complementary (Small chart_unique reads_iff)
open LatticeChart (Complement)

def SmallWave (p : ℝ) := |p| ≤ 1/40000

theorem small_near : ∀ᶠ p in 𝓝 (0:ℝ), SmallWave p :=
  ((continuous_abs.continuousAt (x := (0:ℝ))).eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1/40000 by norm_num))).mono fun _ h => le_of_lt h

theorem bare_bound (hp : SmallWave p) (x : Point) (i j : I) :
    |eval x (bare p i j)| ≤ 1/20000 := by
  have he : |p * Real.cos (x 0)| ≤ 1/40000 := by
    rw [← wave_eval]; exact (wave_le p x).trans hp
  have h₂ : (p * Real.cos (x 0))^2 ≤ (1/40000 : ℝ)^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (show (0:ℝ) < 1/40000 by norm_num)]; exact he)
  have h₁ := abs_le.mp he
  fin_cases i <;> fin_cases j <;>
    simp [bare,block,map_smul,abs_le] <;>
    constructor <;> nlinarith only [h₁.1,h₁.2,h₂,sq_nonneg (p*Real.cos (x 0))]

theorem small_trial (s : ℝ) (hH : H ≠ 0) (hp : SmallWave p) :
    Small (-4*H) (data s H p) (trial s H p) := by
  intro x i j
  change |eval x ((((2/(-4*H))*Real.exp (-s)) • trial s H p) i j)| ≤ _
  rw [trial,smul_smul,Real.exp_neg,
    show (2/(-4*H)* (Real.exp s)⁻¹)*(H*Real.exp s) = -(1/2:ℝ) by field_simp [hH]; ring,
    Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,abs_mul,abs_neg,
    abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
  linarith only [bare_bound hp x i j]

variable (hd : Ball s u.t (data s H p)) (hp : SmallWave p)
include hd hp

theorem momentum : u.P (data s H p) = trial s H p := by
  have ht := trial_sym s H p
  refine (chart_unique hd ht ((reads_iff hd ht).mpr ?_) (small_trial s (branch u) hp) ?_ ?_).symm
  · have e : trial s H p - u.P (data s H p) = correction s H p - u.Z (data s H p) := by
      rw [Atlas.P,show (data s H p).1 = s from rfl,← sub_sub,correction_eq hd]
    rw [e,sub_eq_add_neg]
    exact (correction_cut s H p).add (u.complement _).neg
  · rw [core hd]
    exact scalar s H p
  · rw [core hd]
    exact vector s H p

theorem corrected : u.Z (data s H p) = correction s H p := by
  rw [← correction_eq hd,← momentum hd hp,Atlas.P,
    show (data s H p).1 = s from rfl,add_sub_cancel_left]

#print axioms momentum
#print axioms corrected

end ADM.Quantum.TorusAtlas.Stripe
