import TorusMotionSourceBase

/-! # First differences of the polarised scalar source -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

theorem source_diff (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 →
      L (scalarSource u p.1 - scalarSource u p.2) ≤ K * ‖p.1 - p.2‖ * H2 (waveQ p.2) := by
  obtain ⟨C,hc,hC⟩ := curvature u
  obtain ⟨D,hd,hD⟩ := curvature_diff u
  obtain ⟨A,ha,hA⟩ := alpha_bound s c
  obtain ⟨B,hb,hB⟩ := alpha_lip s c
  obtain ⟨E,he,hE⟩ := (lower_factored u).diff
  refine ⟨E+A*D+B*C,by positivity,?_⟩
  filter_upwards [hA.prod_nhds hC,hD,hB,hE] with p hp h₁ h₂ h₃ hw
  have hr := (h₁ hw).2
  rw [hw] at hr
  rw [source_eq,source_eq,show lowerSource u p.1 - alpha c p.1.1 • rho (u.core p.1) -
    (lowerSource u p.2 - alpha c p.2.1 • rho (u.core p.2)) =
    (lowerSource u p.1 - lowerSource u p.2) - (alpha c p.1.1 •
      (rho (u.core p.1) - rho (u.core p.2)) +
      (alpha c p.1.1 - alpha c p.2.1) • rho (u.core p.2)) from by
        rw [smul_sub,sub_smul]; abel]
  refine (gauge_L_sub _ _).trans ((add_le_add (h₃ hw) (L_add _ _)).trans ?_)
  rw [L_smul,L_smul]
  have hl := mul_le_mul hp.1 hr (L_nonneg _) ha.le
  have ht := mul_le_mul h₂ hp.2.2.2.1 (L_nonneg _) (by positivity)
  exact (add_le_add (mul_le_mul_of_nonneg_left (G_le_H2 _) (by positivity))
    (add_le_add hl ht)).trans_eq (by ring)

#print axioms source_diff

end ADM.Quantum.Motion
