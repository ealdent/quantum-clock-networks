import ADMHalfDensity
import HJProducts

/-! # Two half-density tests with arbitrary smearings

Their local-volume dependence cancels exactly from the DeWitt
contraction. The result on the product wave is a constant, even for a
lapse with zero mean.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 870000

def smearedHalf (f : R) : L := region.constant f * halfDensity

theorem smearedHalf_one : smearedHalf 1 = halfDensity := by
  rw [smearedHalf, map_one, one_mul]

theorem smearedHalf_mom (z : Q) (f : R) :
    region.mom z (smearedHalf f) = pack (volumeCovector z (f * halfWeight z)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro h hs
  rw [smearedHalf, Region.velocity_mul, Region.velocity_const, Region.read_const,
    zero_mul, zero_add, velocity_halfDensity, velocity_v, project_pack _ hs, unpack_pack,
    Symbol.test, volume_contract, mul_assoc]
  rfl

private theorem collapse (N f g₁ : R) (z : Q) :
    N * (f * halfWeight z) * (g₁ * halfWeight z) * (g z).v =
      (1/4:ℝ) • (N*f*g₁) := by
  apply eval_ext
  intro x
  have h := congrArg (eval x) (inv_sq_volume z)
  simp only [halfWeight, map_mul, map_pow, map_one, map_smul, smul_eq_mul] at h ⊢
  rw [show eval x (half R) = 1 / 2 from rfl]
  linear_combination (eval x N * eval x f * eval x g₁ / 4) * h

theorem smearedHalf_gamma (N f g₁ : R) (z : Q) :
    region.calculus.value z
      ((normal (Interaction.const 0) 0 N).N (smearedHalf f) (smearedHalf g₁)) =
        (-3/32:ℝ) * avg (N*f*g₁) := by
  rw [((normal (Interaction.const 0) 0 N).sym z).on_atom]
  change pairing (region.mom z (smearedHalf f)) ((kernel N).A z
    (region.mom z (smearedHalf g₁))) = _
  rw [kernel_pairing, smearedHalf_mom, smearedHalf_mom, unpack_pack, unpack_pack,
    Symbol.test, volume_pair, collapse, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change (-3/8:ℝ) * ((1/4:ℝ) * avg (N*f*g₁)) = _
  ring

theorem smearedHalf_kinetic (N f g₁ : R) :
    gravK N (mult (smearedHalf f) (atom (smearedHalf g₁))) =
      ((3/16:ℂ) * (avg (N*f*g₁):ℂ)) • seed := by
  have e := gravK_mul_atom N (smearedHalf f) (smearedHalf g₁)
  rw [br_apply, gravK_atom, map_zero, sub_zero] at e
  rw [e]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, atom_apply,
    smearedHalf_gamma, seed_apply, mul_one]
  push_cast
  ring

theorem half_kinetic (N : R) :
    gravK N (mult halfDensity (atom (region.constant N * halfDensity))) =
      ((3/16:ℂ) * (avg (N^2):ℂ)) • seed := by
  simpa only [smearedHalf_one, mul_one, pow_two] using smearedHalf_kinetic N 1 N

theorem lapse_square_pos {N : R} (hN : N ≠ 0) : 0 < avg (N^2) := by
  obtain ⟨x,hx⟩ : ∃ x : Point, eval x N ≠ 0 := by
    by_contra! h
    exact hN (eval_ext fun y => by rw [h, map_zero])
  exact avg_pos_of_point _ (fun y => by rw [map_pow]; exact sq_nonneg _) x
    (by rw [map_pow]; exact sq_pos_of_ne_zero hx)

#print axioms smearedHalf_mom
#print axioms smearedHalf_gamma
#print axioms smearedHalf_kinetic
#print axioms half_kinetic
#print axioms lapse_square_pos
end ADM.Quantum.Weight
