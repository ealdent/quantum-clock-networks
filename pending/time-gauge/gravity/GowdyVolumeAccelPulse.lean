import GowdyVolumeAccelLink

/-! # Indefinite acceleration at every log area

Excite ψ at one site, then increase q there. The weighted ψ gradient
and the q gradient both increase, so both coefficients of the
off-diagonal entry have the same strict sign. A single prepared
vector therefore works at every initial time and every signed scale.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor Filter Real
open scoped Topology InnerProductSpace Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {N m : ℕ} [NeZero m] (δ η b : ℝ)

theorem q_on_pulse (hm : 3 ≤ m) (i : ZMod N) :
    edgeQ δ i (nextQ 0 (pulse N m)) = edgePsi δ i (pulse N m) := by
  simp only [edgeQ,nextQ,(pulse_zeroQ N m).read_add hm,edgePsi,pulse_read hm]

theorem wall_increase (hm : 3 ≤ m) (i : ZMod N) :
    wall δ η b i (nextQ 0 (pulse N m)) - wall δ η b i (pulse N m) =
      (if i = 0 then (exp δ ^ 2 - 1) * (edgePsi η 0 (pulse N m))^2 else 0) +
        (exp b)^2 * (edgePsi δ i (pulse N m))^2 := by
  rw [(pulse_zeroQ N m).wall_eq,wall,q_on_pulse δ hm,nextQ,edgePsi_add,
    (pulse_zeroQ N m).read_add hm]
  by_cases h : i = 0
  · simp only [h,if_true]
    ring
  simp only [if_neg h,Real.exp_zero]
  ring

variable [NeZero N]

theorem potential_increase (hN : 2 ≤ N) (hm : 3 ≤ m) :
    potential δ η b (nextQ 0 (pulse N m)) - potential δ η b (pulse N m) =
      N * (exp δ ^ 2 - 1) * η^2 + (exp b)^2 * (2 * N * δ^2) := by
  have hi : (1 : ZMod N) ≠ 0 := by rw [Ne,ZMod.one_eq_zero_iff]; omega
  have he : edgePsi η 0 (pulse N m) = (spacing N)⁻¹ * (-η) := by
    simp [edgePsi,pulse_read hm,hi]
  have hs := pulse_potential hN hm δ δ b
  rw [potential] at hs
  simp only [(pulse_zeroQ N m).wall_eq] at hs
  rw [potential,potential,← mul_sub,← Finset.sum_sub_distrib]
  simp only [wall_increase δ η b hm,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,← Finset.mul_sum]
  rw [mul_add,mul_left_comm (2*π*spacing N) (exp b ^ 2),hs,he]
  have hp := pi_pos
  have hn := NeZero.pos N
  rw [spacing]
  field_simp

variable (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v" => fixedOrigin N m δ η hbar

theorem pulse_cross (hN : 2 ≤ N) (hm : 3 ≤ m) :
    (⟪point δ η hbar (nextQ 0 (pulse N m)),numerator (physical A) b v⟫_ℂ).re =
      hbar / (2 * δ) * (N * (exp δ ^ 2 - 1) * η^2) +
      (exp b)^2 * (hbar / (2 * δ) * (2 * N * δ^2)) := by
  rw [origin_cross δ η hbar hm (pulse_zeroQ N m),potential_increase δ η b hN hm]
  ring

theorem rotor_signs (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) {s : ℝ} (hs : s^2 = 1) :
    Signed (regulator N m δ η hbar) s := by
  have he : 0 < exp δ ^ 2 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (one_lt_exp_iff.mpr hδ) (by decide : 2 ≠ 0))
  have hn := NeZero.pos N
  exact signs (physicalExpansion A) (by positivity) (by positivity)
    (origin_diagonal δ η hbar hm) (fun t => pulse_cross δ η t hbar hN hm) hs


#print axioms q_on_pulse
#print axioms wall_increase
#print axioms potential_increase
#print axioms pulse_cross
#print axioms rotor_signs
end ADM.Gowdy.VolumeAccel
