import ChernNormPair
import ChernNormSegment
import HJTilt

/-! # A nonzero double commutator on the unrestricted wave domain -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 940000

open HJ

theorem lapse_pos {N : R} (hn : ∀ x, 0 < eval x N) :
    ∃ z : Q, 0 < (pairAt N (ofLabel label) (ofLabel label)).val z := by
  obtain ⟨z,hz⟩ := momentum_nonzero
  exact ⟨z,(lapse_pos_iff hn z).mpr hz⟩

theorem self_pos : ∃ z : Q, 0 < (pairAt 1 (ofLabel label) (ofLabel label)).val z :=
  lapse_pos (fun _ => by rw [map_one]; exact one_pos)

theorem self_ne_zero : pairAt 1 (ofLabel label) (ofLabel label) ≠ 0 := by
  obtain ⟨z,hz⟩ := self_pos
  exact fun h => hz.ne' (congrFun (congrArg Subtype.val h) z)

/-- The double commutator does not depend on the self-interaction or
the cosmological constant. This is an identity on all polynomial waves. -/
theorem double_commutator (u : Interaction) (Λ : ℝ) (N : R) :
    br (br (H u Λ N) (mult label)) (mult label) = (-2:ℂ) • mult (γ N label label) := by
  have he : br (H u Λ N) (mult label) = br (gravK N) (mult label) := by
    rw [H_base, br, br, add_mul, mul_add, mult_comm]
    abel
  rw [he]
  exact gravK_double N label label

theorem double_ne_zero_lapse (u : Interaction) (Λ : ℝ) {N : R}
    (hn : ∀ x, 0 < eval x N) : br (br (H u Λ N) (mult label)) (mult label) ≠ 0 := by
  obtain ⟨z,hz⟩ := lapse_pos hn
  rw [pairAt_label, ofLabel_eval] at hz
  rw [double_commutator]
  intro h
  have h0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  have he := LinearMap.congr_fun h0 seed
  rw [mult_seed, LinearMap.zero_apply] at he
  have e := atom_apply (γ N label label) z
  rw [he, Submodule.coe_zero, Pi.zero_apply] at e
  exact hz.ne' (Complex.ofReal_eq_zero.mp e.symm)

theorem double_ne_zero (u : Interaction) (Λ : ℝ) :
    br (br (H u Λ 1) (mult label)) (mult label) ≠ 0 :=
  double_ne_zero_lapse u Λ (fun _ => by rw [map_one]; exact one_pos)

#print axioms lapse_pos
#print axioms self_pos
#print axioms self_ne_zero
#print axioms double_commutator
#print axioms double_ne_zero_lapse
#print axioms double_ne_zero
end ADM.Quantum.Chern
