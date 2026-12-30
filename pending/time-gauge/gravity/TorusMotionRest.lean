import TorusMotionData

/-! # Mixed and spatial terms in the excess energy -/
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

def restTerm (u : Atlas s c) (d : Input) :=
  remainder u d - EinsteinVertex.action (u.core d) + avg (pair (waveTest u d) (waveP u d))

theorem size_nn (d : Input) : 0 ≤ waveSize d :=
  (G_nonneg _).trans (G_le_size _)

theorem test_M (u : Atlas s c) :
    ∀ᶠ d in 𝓝 (center s), M (waveTest u d) ≤ G (waveQ d) := by
  filter_upwards [test_small u one_pos] with d h
  rw [one_mul] at h
  exact (le_add_of_nonneg_right (G_nonneg _)).trans h

theorem restTerm_bound {K : ℝ} (u : Atlas s c)
    (hb : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ K * waveSize d) :
    ∀ᶠ d in 𝓝 (center s),
      |restTerm u d| ≤ (2+K) * G (waveQ d) * waveSize d := by
  obtain ⟨_,_,hc⟩ := curvature u
  filter_upwards [hb,hc,remainder_small u one_pos,test_M u] with d h h₁ h₂ h₃
  rw [one_mul] at h₂
  have ha : |EinsteinVertex.action (u.core d)| ≤ G (waveQ d)^2 := by
    rw [abs_of_nonpos (by linarith only [h₁.1,sq_nonneg (G (waveQ d))])]
    linarith only [h₁.2.1,sq_nonneg (G (waveQ d))]
  have hp := (M_cs _ _).trans (mul_le_mul h₃ h (M_nonneg _) (G_nonneg _))
  have hsq : G (waveQ d)^2 ≤ G (waveQ d) * waveSize d := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (G_le_size d) (G_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (h₂.trans hsq) (ha.trans hsq))) hp)
    |>.trans_eq (by ring)

theorem test_pair_diff {K : ℝ} (u : Atlas s c)
    (hb : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ K * waveSize d)
    (hd : ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      M (waveP u p.1 - waveP u p.2) ≤ K * ‖p.1 - p.2‖ * waveSize p.2)
    (hk : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      |avg (pair (waveTest u p.1) (waveP u p.1)) -
       avg (pair (waveTest u p.2) (waveP u p.2))| ≤
        C * ‖p.1 - p.2‖ * G (waveQ p.2) * waveSize p.2 := by
  obtain ⟨D,hD,h⟩ := test_diff u
  have hk' := zero_lt_one.trans_le hk
  refine ⟨K + D*K,by positivity,?_⟩
  filter_upwards [(test_M u).prod_nhds hb,h,hd] with p hp h₁ h₂ hw hv
  have ht := hp.1
  rw [hw] at ht
  have hp₁ := (M_cs _ _).trans (mul_le_mul ht (h₂ hw hv) (M_nonneg _) (G_nonneg _))
  have hp₂ := (M_cs _ _).trans
    (mul_le_mul (h₁ hw) hp.2 (M_nonneg _)
      (mul_nonneg (mul_nonneg hD.le (norm_nonneg _)) (G_nonneg _)))
  rw [pair_sub,map_sub] at hp₁
  rw [sub_pair,map_sub] at hp₂
  exact (abs_sub_le _ _ _).trans ((add_le_add hp₁ hp₂).trans_eq (by ring))

#print axioms size_nn
#print axioms test_M
#print axioms restTerm_bound
#print axioms test_pair_diff

end ADM.Quantum.Motion
