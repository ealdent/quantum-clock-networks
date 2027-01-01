import GowdyVolumeMoving

/-! # Narrower two-field tents on an unchanged physical lattice

R scales only the preparation. Both sampled fields on its support are
less than 2/R in absolute value. Momentum estimates use cancellation
of the common scale in an auxiliary difference quotient. -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000
set_option maxRecDepth 3400

def state (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar R : ℝ) :
    fixed (lattice N m δ η hbar) :=
  VolumeTrial.state N m (R*δ) (R*η) hbar

theorem state_norm (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar R : ℝ) :
    ‖state N m δ η hbar R‖ = 1 :=
  VolumeTrial.state_norm N m (R*δ) (R*η) hbar

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η R : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "X" => product N m (R*δ) (R*η)
local notation "v" => state N m δ η hbar R

private theorem unscale {x : ℝ} (hR : 0 < R) (h : |R * x| < 2) : |x| < 2/R := by
  rw [abs_mul,abs_of_pos hR] at h
  exact (lt_div_iff₀ hR).mpr ((mul_comm _ _).trans_lt h)

omit [NeZero m] in
theorem support (hR : 0 < R) {c : Config N m} (h : (X) c ≠ 0) (i : ZMod N) :
    |readQ δ i c| < 2/R ∧ |readPsi η i c| < 2/R := by
  have he := product_support h i
  simp only [readQ,readPsi,mul_assoc] at he
  exact ⟨unscale hR he.1,unscale hR he.2⟩

theorem state_support (hR : 0 < R) {c : Config N m} (h : (v).val c ≠ 0) (i : ZMod N) :
    |readQ δ i c| < 2/R ∧ |readPsi η i c| < 2/R := by
  change (VolumeTrial.state N m (R*δ) (R*η) hbar).val c ≠ 0 at h
  rw [VolumeTrial.state_apply] at h
  exact support hR (c := c) (right_ne_zero_of_mul h) i

theorem factor_scale (n : ℕ) (hR : 0 < R) (t : ℝ) :
    factor n (R*t) (R*hbar) = factor n t hbar := by
  rw [factor,factor,show 2*(R*t)*spacing n = R*(2*t*spacing n) by ring]
  exact mul_div_mul_left _ _ hR.ne'

local notation "B" => lattice N m (R*δ) (R*η) (R*hbar)

theorem p_scale (hR : 0 < R) (i : ZMod N) : (B).p i = (A).p i := by
  ext x c
  rw [p_apply,p_apply,factor_scale hbar N hR]

theorem M_scale (hR : 0 < R) (i : ZMod N) : (B).M i = (A).M i := by
  ext x c
  rw [M_apply,M_apply,factor_scale hbar N hR]

theorem p_bound (hR : 0 < R) (hδ : 0 < δ) (i : ZMod N) :
    ‖(A).p i (X)‖ ≤ 3*|R*hbar| * (‖X‖ / spacing N) := by
  rw [← p_scale hbar hR]
  exact VolumeTrial.p_bound (R*hbar) (mul_pos hR hδ) i

theorem M_bound (hR : 0 < R) (hη : 0 < η) (i : ZMod N) :
    ‖(A).M i (X)‖ ≤ 3*|R*hbar| * (‖X‖ / spacing N) := by
  rw [← M_scale hbar hR]
  exact VolumeTrial.M_bound (R*hbar) (mul_pos hR hη) i

theorem M_support (hR : 0 < R) (i : ZMod N) (c : Config N m)
    (h : (A).M i (X) c ≠ 0) : |readQ δ i c| < 2/R := by
  rw [← M_scale hbar hR] at h
  have he := VolumeTrial.M_support (R*hbar) i c h
  rw [readQ,mul_assoc] at he
  exact unscale hR he

theorem down_M_bound (hR : 1 ≤ R) (hη : 0 < η) (i : ZMod N) :
    ‖(A).down i ((A).M i (X))‖ ≤
      Real.exp 2 * (3*|R*hbar| * (‖X‖ / spacing N)) := by
  have hr := zero_lt_one.trans_le hR
  apply le_trans _ (mul_le_mul_of_nonneg_left (M_bound (m:=m) (δ:=δ) hbar hr hη i)
    (Real.exp_pos _).le)
  apply VolumeTrial.diagonal_bound (U := fun c => Real.exp (-readQ δ i c)) (Real.exp_pos _).le
  intro c hc
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (neg_le_abs _).trans ((M_support hbar hr i c hc).le.trans
    (div_le_self (by norm_num) hR))

#print axioms state
#print axioms state_norm
#print axioms support
#print axioms state_support
#print axioms factor_scale
#print axioms p_scale
#print axioms M_scale
#print axioms p_bound
#print axioms M_bound
#print axioms M_support
#print axioms down_M_bound
end ADM.Gowdy.VolumeNarrow
