import TorusMotionRest
import TorusMotionKinetic
import TorusMotionWeight

/-! # The exact clock Hamiltonian split and its first differences -/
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

theorem restTerm_diff {K : ℝ} (u : Atlas s c)
    (hb : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ K * waveSize d)
    (hd : ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      M (waveP u p.1 - waveP u p.2) ≤ K * ‖p.1 - p.2‖ * waveSize p.2)
    (hk : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      |restTerm u p.1 - restTerm u p.2| ≤
        C * ‖p.1 - p.2‖ * G (waveQ p.2) * waveSize p.2 := by
  obtain ⟨A,ha,hA⟩ := remainder_lip u
  obtain ⟨B,hb',hB⟩ := curvature_diff u
  obtain ⟨D,hd',hD⟩ := test_pair_diff u hb hd hk
  refine ⟨A+B+D,by positivity,?_⟩
  filter_upwards [hA,hB,hD] with p h₁ h₂ h₃ hw hv
  have h := (h₂ hw).1
  rw [hw] at h
  have he : G (waveQ p.2)^2 ≤ G (waveQ p.2) * waveSize p.2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (G_le_size _) (G_nonneg _)

  have hl := (h₁ hw).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hr := h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  unfold restTerm
  rw [add_sub_add_comm,sub_sub_sub_comm]
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hl hr)) (h₃ hw hv)).trans_eq (by ring))

theorem balance (hd : Ball s u.t d) :
    excess u d = weight u d * (kineticTerm u d + restTerm u d) := by
  rw [waveEnergy_eq hd,weight,waveEnergy,kineticTerm,restTerm,remainder,curvature_wave hd]
  ring

#print axioms restTerm_diff
#print axioms balance

end ADM.Quantum.Motion
