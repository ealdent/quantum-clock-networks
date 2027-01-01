import DustVolumeSymmetry
import DustTowerEnergy

/-!
# Testing every tower completion against total volume

The dense domain is the range of the injective representation of the
whole spatial kernel. On this domain the represented volume is a
genuine linear operator. Neither symmetry nor continuity holds.
-/
noncomputable section
namespace ADM.Quantum.Dust
open DustEnergy FieldTest
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {u : Interaction} {Λ : ℝ}
variable (T : Towers (W := ↥spatialKernel) (reducedH u Λ)) (B : Band)

theorem tower_h_bound (x : spatialKernel) :
    ‖T.encode B (reducedH u Λ x)‖ ≤ -B.lo * ‖T.encode B x‖ := by
  rw [T.intertwines]
  exact ((T.energy B).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (T.energy_bound B) (norm_nonneg _))

theorem tower_h_symmetric :
    formSymmetric (V := ↥spatialKernel) (K := T.Space B) (T.encode B) (reducedH u Λ) :=
  T.symmetric B

theorem tower_volume_unbounded (c : ℝ) :
    ∃ x : spatialKernel, c * ‖T.encode B x‖ < ‖T.encode B (reducedVolume x)‖ :=
  volume_unbounded u Λ (T.encode_injective B) (tower_h_bound T B) c

theorem tower_volume_defect (c : ℝ) :
    ∃ n : ℕ, c * ‖T.encode B (volumePower n)‖ * ‖T.encode B (reducedH u Λ (volumePower n))‖ <
      ‖volumeError (T.encode B) (volumePower n) (reducedH u Λ (volumePower n))‖ :=
  volume_defect_unbounded u Λ (T.encode_injective B) (tower_h_symmetric T B) (tower_h_bound T B) c

def coreVolume : Module.End ℂ (T.Core B) :=
  (T.toCore B).toLinearMap.comp (reducedVolume.comp (T.toCore B).symm.toLinearMap)

theorem coreVolume_apply (x : spatialKernel) :
    coreVolume T B (T.toCore B x) = T.toCore B (reducedVolume x) := by
  change T.toCore B (reducedVolume ((T.toCore B).symm (T.toCore B x))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem from_core {W : Type} [AddCommGroup W] [Module ℂ W]
    {H : Module.End ℂ W} (S : Towers H) (L : Band)
    (A : Module.End ℂ W) (M : Module.End ℂ (S.Core L))
    (act : ∀ x, M (S.toCore L x) = S.toCore L (A x)) (h : M.IsSymmetric) :
    formSymmetric (S.encode L) A := by
  intro x y
  have e := h (S.toCore L x) (S.toCore L y)
  rw [act, act, S.core_inner, S.core_inner] at e
  exact e

theorem coreVolume_not_symmetric : ¬ (coreVolume T B).IsSymmetric :=
  fun h => volume_not_symmetric u Λ (T.encode_injective B) (tower_h_symmetric T B)
    (from_core T B reducedVolume (coreVolume T B) (coreVolume_apply T B) h)

theorem coreVolume_not_continuous : ¬ Continuous (coreVolume T B) := by
  intro h
  let L : T.Core B →L[ℂ] T.Core B := ⟨coreVolume T B,h⟩
  obtain ⟨x,hx⟩ := tower_volume_unbounded T B ‖L‖
  have e := L.le_opNorm (T.toCore B x)
  change ‖coreVolume T B (T.toCore B x)‖ ≤ ‖L‖ * ‖T.toCore B x‖ at e
  rw [coreVolume_apply] at e
  exact hx.not_ge e

theorem tower_volume_obstruction :
    ¬ (coreVolume T B).IsSymmetric ∧ ¬ Continuous (coreVolume T B) ∧
    ∀ M : T.Space B →L[ℂ] T.Space B, ¬ ∀ x, M (T.encode B x) = T.encode B (reducedVolume x) :=
  ⟨coreVolume_not_symmetric T B, coreVolume_not_continuous T B,
    no_continuous_volume u Λ (T.encode_injective B) (tower_h_bound T B)⟩

#print axioms tower_h_bound
#print axioms tower_h_symmetric
#print axioms tower_volume_unbounded
#print axioms tower_volume_defect
#print axioms coreVolume_apply
#print axioms coreVolume_not_symmetric
#print axioms coreVolume_not_continuous
#print axioms tower_volume_obstruction
end ADM.Quantum.Dust
