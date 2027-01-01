import GowdyVolumeUVFrozenIdent
import GowdyVolumePhaseBase

/-! # Vacuum estimates for the frozen spinor

The fast phase has a possibly large rate. Multiplying it by the
corresponding coefficient first gives a uniform bound at small shear,
including zero.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase phase_norm)
open VolumePhase (phase_lipschitz)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000

private theorem vacuum_fst (g t : ℝ) :
    (spinor g t vacLabel.val).1 =
      phase (-(slow g)*t) * ((1+e g : ℝ):ℂ) - phase (-(slow g+gap g)*t) * (e g:ℂ) := by
  simp [spinor,vacLabel]

private theorem vacuum_snd (g t : ℝ) :
    (spinor g t vacLabel.val).2 =
      phase (-(slow g+gap g)*t) * (d g:ℂ) - phase (-(slow g)*t) * (d g:ℂ) := by
  simp [spinor,vacLabel]

private theorem coefficients (g : ℝ) (hg : |g| ≤ 1) :
    |d g| ≤ |g|^2 ∧ |1+e g| + |e g| ≤ 2 := by
  have hr := rho_pos g
  have ht : rho g ≤ tau g := by
    apply (sq_le_sq₀ hr.le (by unfold tau; positivity)).mp
    linarith only [tau_sq g,show 0 ≤ g^4 by positivity]
  have hq : g^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg g) hg 2
  have he : 0 ≤ e g := div_nonneg (sub_nonneg.mpr ht) (by positivity)
  constructor
  · rw [d,abs_of_nonneg (by positivity),sq_abs]
    exact div_le_self (sq_nonneg g) (by linarith only [rho_ge g])
  · rw [abs_of_nonneg (by positivity : 0 ≤ 1+e g),abs_of_nonneg he]
    have hh : e g ≤ 1/2 := by
      rw [e,div_le_iff₀ (by positivity),tau]
      linarith only [hq,rho_ge g]
    linarith only [hh]

private theorem tone (a x t u : ℝ) :
    ‖phase (-a*t) * (x:ℂ) - phase (-a*u) * (x:ℂ)‖ ≤ |a*x| * |t-u| := by
  rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (phase_lipschitz _ _) (abs_nonneg x)).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_neg,abs_mul]
  ring

private theorem tones (a b x y t u : ℝ) :
    ‖(phase (-a*t) * (x:ℂ) - phase (-b*t) * (y:ℂ)) -
      (phase (-a*u) * (x:ℂ) - phase (-b*u) * (y:ℂ))‖ ≤
      (|a*x| + |b*y|) * |t-u| := by
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (tone a x t u) (tone b y t u))

theorem vacuum_norm (g t : ℝ) (hg : |g| ≤ 1) :
    ‖(spinor g t vacLabel.val).1‖ ≤ 2 ∧ ‖(spinor g t vacLabel.val).2‖ ≤ 2 * |g|^2 := by
  obtain ⟨hd,he⟩ := coefficients g hg
  rw [vacuum_fst,vacuum_snd]
  constructor <;> refine (norm_sub_le _ _).trans ?_ <;>
    simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  · exact he
  · linarith only [hd]

theorem vacuum_velocity (g t u : ℝ) (hg : |g| ≤ 1) :
    ‖(spinor g t vacLabel.val).1 - (spinor g u vacLabel.val).1‖ ≤
      2 * |g|^2 * |t-u| ∧
    ‖(spinor g t vacLabel.val).2 - (spinor g u vacLabel.val).2‖ ≤
      2 * |g| * |t-u| := by
  obtain ⟨hd,he⟩ := coefficients g hg
  rw [vacuum_fst,vacuum_fst,vacuum_snd,vacuum_snd]
  have he' : (slow g + gap g) * e g = (g/4) * d g := by
    rw [add_mul,gap_e,← slow_e]
    ring
  have hd' : (slow g + gap g) * d g = (g/4) * (1 + e g) := by
    rw [add_mul,gap_d,slow_d]
    ring
  have hq : |g/4| = |g|/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  constructor <;> refine (tones _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  · rw [he',slow_e,abs_mul,hq,two_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hg]) |>.trans hd)
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hg]) |>.trans hd)
  · rw [hd',slow_d,abs_mul,abs_mul,hq,← mul_add]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |g|/4)).trans ?_
    linarith only [abs_nonneg g]

theorem vacuum_overlap_time (g t : ℝ) (hg : |g| ≤ 1) :
    ‖(spinor g t vacLabel.val).1 - 1‖ ≤ 2 * |g|^2 * |t| := by
  simpa only [spinor_zero,vacLabel,sub_zero] using (vacuum_velocity g t 0 hg).1

theorem vacuum_overlap (g t : ℝ) (hg : |g| ≤ 1) :
    ‖(spinor g t vacLabel.val).1 - 1‖ ≤ 2 * |g|^2 * (1+|t|) :=
  (vacuum_overlap_time g t hg).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

#print axioms vacuum_norm
#print axioms vacuum_velocity
#print axioms vacuum_overlap_time
#print axioms vacuum_overlap

end ADM.Gowdy.VolumeUV.Frozen
