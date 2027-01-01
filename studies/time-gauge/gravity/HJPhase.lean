import HJRelations
import HJTilt

/-! # Formal gravitational phases with no reference matter

The phase is c times total volume plus the powers of a formal
coefficient multiplying the curvature and scalar gradient potential.
Here c is either nonzero real branch fixed by positive Λ.
All coefficient identities are equalities of integrated functions.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def correction (c : ℝ) : ℕ → Integrated := system.phase c
def phase (c : ℝ) : ℕ → Integrated
  | 0 => c • volume
  | n+1 => correction c n

def localVolume (N : R) := ofLabel (smearedVolume N)

variable (Λ c : ℝ) (N : R)

theorem volume_pair : pairAt N volume volume = (-3/8:ℝ) • localVolume N := by
  apply Subtype.ext
  funext z
  simp only [volume, localVolume, pairAt_label, ofLabel_eval,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  simpa only [smeared_one, mul_one] using
    gamma_volume (potentialDensity (Interaction.const 0) 0 N) N 1 1 z

theorem leading (h : 3*c^2/8 = 2*Λ) :
    pairAt N (phase c 0) (phase c 0) + (2*Λ) • localVolume N = 0 := by
  rw [phase, map_smul, map_smul, LinearMap.smul_apply, volume_pair, smul_smul,
    smul_smul, ← add_smul,
    show c * c * (-3 / 8) + 2*Λ = 0 by linarith, zero_smul]

theorem spatial_phase (X : Vec R) (n : ℕ) : shiftAt X (phase c n) = 0 := by
  cases n with
  | zero => rw [phase, map_smul, static_volume, smul_zero]
  | succ n => exact system.static_phase c n X

theorem phase_weight (n : ℕ) :
    scaleAt (phase c n) = ((3/2:ℝ) - n) • phase c n := by
  cases n with
  | zero =>
    have h : scaleAt volume = (3/2:ℝ) • volume := by
      apply Subtype.ext
      funext z
      rw [volume, scaleAt_label]
      exact dilation_volume z
    rw [phase, map_smul, h, Nat.cast_zero, sub_zero, smul_comm]
  | succ n =>
    rw [Nat.cast_succ, show (3/2:ℝ) - (n + 1) = Gradient.wt n by unfold Gradient.wt; ring]
    exact system.phase_weight c n

theorem first_correction : correction c 0 = (4 / c) • curvature 1 := by
  rw [correction, system.phase_eq c 0, Gradient.System.source]
  have e : 2 / (c * Gradient.wt 0) = 4 / c := by
    simp only [Gradient.wt, Nat.cast_zero, sub_zero, div_eq_mul_inv, mul_inv_rev]
    norm_num
    ring
  rw [e]
  rfl

def potential : ℕ → Integrated
  | 0 => (2*Λ) • localVolume N
  | 1 => curvature N
  | _+2 => 0

/-- The uncontracted Hamilton--Jacobi equation, as a full
antidiagonal sum at every order and every smooth lapse. -/
theorem hj (h : 3*c^2/8 = 2*Λ) (hc : c ≠ 0) (n : ℕ) :
    (∑ i ∈ antidiagonal n, pairAt N (phase c i.1) (phase c i.2)) +
      potential Λ N n = 0 := by
  have outer (k : ℕ) : pairAt N (phase c 0) (phase c (k+1)) +
      pairAt N (phase c (k+1)) (phase c 0) =
      (2*c) • pairAt N volume (correction c k) := by
    rw [sym N (phase c (k+1)), phase, phase, map_smul, LinearMap.smul_apply, two_mul,
      add_smul]
  match n with
  | 0 => simpa only [Nat.antidiagonal_zero, sum_singleton, potential] using leading Λ c N h
  | 1 =>
    rw [Nat.sum_antidiagonal_succ, Nat.antidiagonal_zero, sum_singleton, potential]
    simp only [Nat.zero_add]
    rw [outer, add_comm]
    exact system.first c hc N
  | k+2 =>
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ', potential, add_zero]
    rw [← add_assoc (pairAt N (phase c 0) (phase c (k+2))), outer (k+1)]
    exact system.higher c hc N k

#print axioms leading
#print axioms spatial_phase
#print axioms phase_weight
#print axioms first_correction
#print axioms hj
end ADM.Quantum.HJ
