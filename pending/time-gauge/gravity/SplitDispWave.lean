import SplitDispWaveOrthogonal

/-! # The two axial frequency squares on actual lattice harmonics -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit TorusSpace Finset SplitADM Repeat Real
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

variable {L : Second}

/-- The metric and momentum phases can be chosen independently. -/
theorem harmonic (hk : Nonalias n k) (δ ε a b σ : ℝ) {J : Cell n → ℝ}
    (hL : SecondAlong L (a • cosMode n k δ) (b • cosMode n k ε) J)
    (hJ : J = (-(σ^2)) • (a • cosMode n k δ)) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε)) =
      (b^2 + (4 * σ^2 - 3 * (sin (k * mesh n) / mesh n) *
        (sin (2 * (k * mesh n)) / (2 * mesh n))) * a^2) / 4 := by
  rw [quadraticWith _ _ ((cosMode_axial _ _ _).smul _) hL]
  calc
    _ = mean n ((b^2/2) • (cosMode n k ε)^2 +
        (2*a^2*σ^2) • (cosMode n k δ)^2 -
        (3/2 * a^2 * (sin (k * mesh n) / mesh n) *
          (sin (2 * (k * mesh n)) / (2 * mesh n))) • (sinMode n k δ)^2) := by
      apply congrArg (mean n)
      funext x
      rw [hJ,diff_smul,diff_smul,diff_cos,diff_cos,r1_h,r2_h,
        show (k:ℝ) * (2 * mesh n) = 2 * (k * mesh n) by ring]
      simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,smul_eq_mul]
      ring
    _ = _ := by
      rw [map_sub,map_add,map_smul,map_smul,map_smul,mean_cos_sq hk,mean_cos_sq hk,mean_sin_sq hk]
      simp only [smul_eq_mul]
      ring

theorem old_phases (hk : Nonalias n k) (δ ε a b : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε)) =
      (b^2 + oldSq (mesh n) k * a^2) / 4 := by
  rw [oldSq_symbol]
  refine harmonic (L := ddq) hk δ ε a b _
    (secondAlong_ddq _ _ ((cosMode_axial _ _ _).smul _)) ?_
  rw [diff_smul,diff_smul,dd_cos,smul_comm a]

theorem new_phases (hk : Nonalias n k) (δ ε a b : ℝ)
    (hL : SecondAlong L (a • cosMode n k δ) (b • cosMode n k ε) (lap (a • cosMode n k δ))) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε)) =
      (b^2 + newSq (mesh n) k * a^2) / 4 := by
  rw [newSq_symbol]
  refine harmonic hk δ ε a b _ hL ?_
  rw [lap_smul,lap_cos,smul_comm a]

theorem old_mode (hk : Nonalias n k) (δ a b : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k δ)) =
      (b^2 + oldSq (mesh n) k * a^2) / 4 :=
  old_phases hk δ δ a b

theorem new_mode (hk : Nonalias n k) (δ a b : ℝ)
    (hL : SecondAlong L (a • cosMode n k δ) (b • cosMode n k δ) (lap (a • cosMode n k δ))) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k δ)) =
      (b^2 + newSq (mesh n) k * a^2) / 4 :=
  new_phases hk δ δ a b hL

#print axioms harmonic
#print axioms old_phases
#print axioms new_phases
#print axioms old_mode
#print axioms new_mode
end ADM.Split.Dispersion
