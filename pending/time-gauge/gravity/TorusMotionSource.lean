import TorusMotionSourceBase
import TorusMotionGaugeGradient

/-! # Weak and strong estimates for the trace equation -/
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

theorem source_mean (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), |avg (scalarSource u d)| ≤ ε * G (waveQ d) := by
  obtain ⟨A,ha,hA⟩ := alpha_bound s c
  obtain ⟨_,_,hC⟩ := curvature u
  filter_upwards [hA,hC,G_small u (div_pos he ha),
    (lower_factored u).small (half_pos he)] with d h₁ h₂ hg h₃
  have hg₀ := G_nonneg (waveQ d)
  have ht : |avg (rho (u.core d))| ≤ G (waveQ d)^2 / 2 := by
    have h₀ : EinsteinVertex.action (u.core d) ≤ 0 := by
      linarith only [h₂.1,sq_nonneg (G (waveQ d))]
    exact (abs_of_nonpos h₀).le.trans h₂.2.1
  rw [source_eq,map_sub,map_smul,smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((L_mean _).trans h₃.1) (mul_le_mul h₁ ht (abs_nonneg _) ha.le)).trans ?_
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mp hg) hg₀
  linarith only [h]

theorem source_bounds (u : Atlas s c) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (center s),
    L (scalarSource u d) ≤ K * H2 (waveQ d) ∧
    ∀ f : R, avg f = 0 →
      |avg (f * scalarSource u d)| ≤ K * G (waveQ d) * W (grad chart f) := by
  obtain ⟨A,ha,hA⟩ := alpha_bound s c
  obtain ⟨C,hc,hC⟩ := curvature u
  refine ⟨1 + A*C,by positivity,?_⟩
  filter_upwards [hA,hC,(lower_factored u).small one_pos] with d h₁ h₂ h₃
  rw [source_eq]
  constructor
  · refine (gauge_L_sub _ _).trans ?_
    rw [L_smul]
    refine (add_le_add (h₃.1.trans (mul_le_mul_of_nonneg_left (G_le_H2 _) zero_le_one))
      (mul_le_mul h₁ h₂.2.2.1 (L_nonneg _) ha.le)).trans_eq ?_
    ring
  intro f hf
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add ((L_cs _ _).trans (mul_le_mul (gauge_poincare hf) h₃.1
    (L_nonneg _) (W_nonneg _))) (mul_le_mul h₁ (h₂.2.2.2 f hf)
      (abs_nonneg _) ha.le)).trans_eq (by ring)

#print axioms source_mean
#print axioms source_bounds

end ADM.Quantum.Motion
