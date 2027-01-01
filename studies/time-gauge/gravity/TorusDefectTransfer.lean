import TorusDefectEvent

/-! # A uniform implication between probabilities at the two ends of a motion -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Packet.Charge (ball)
open Short (Section)
variable {R L h T : ℝ} {S : Finset Site}

def Concentrated (S : Finset Site) (j : I) (r δ η h : ℝ) (x : ↥neutral) : Prop :=
  ∀ E : Finset AllOcc, (∀ μ ∈ E, δ ≤ |outside S j (h,μ) - r|) →
    ∑ μ ∈ E, ‖x.val μ‖^2 ≤ η

theorem Concentrated.probe_error {j : I} {r δ η θ ε M : ℝ} {x : ↥neutral}
    (hp : Concentrated S j r δ η h x) (hx : ‖x‖ = 1) (he : 0 < ε)
    (hδ : M * δ ≤ ε/2) (hη : η ≤ ε^2/16) (hθ : |θ| ≤ M) :
    ‖probe S j θ h x - exponential θ r • x‖ < ε := by
  refine phase_error hx he fun E hE => (hp E ?_).trans hη
  intro μ hμ
  apply le_of_not_gt
  intro hi
  apply hE μ hμ
  have hm : 0 < M := by
    by_contra! hn
    have h0 := le_antisymm (hθ.trans hn) (abs_nonneg _)
    have he' := (phase_lip θ (outside S j (h,μ)) r).trans_lt (show _ < ε/2 by
      rw [h0,zero_mul]; exact half_pos he)
    exact hE μ hμ he'
  exact (phase_lip θ (outside S j (h,μ)) r).trans_lt <|
    lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ (abs_nonneg _)) (mul_lt_mul_of_pos_left hi hm)) hδ

theorem transport_norm {P U : AntiWick.Infinite.End} (hu : ∀ y, ‖U y‖ = ‖y‖)
    {x : ↥neutral} (hx : ‖x‖ = 1) (z : ℂ) :
    ‖P (U x) - z • U x‖ ≤ ‖P * U - U * P‖ + ‖P x - z • x‖ := by
  have h1 := (P * U - U * P).le_opNorm x
  rw [hx,mul_one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply] at h1
  have h2 := hu (P x - z • x)
  rw [map_sub,map_smul] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U (P x)) _).trans (add_le_add h1 h2.le)

#print axioms Concentrated.probe_error
#print axioms transport_norm

end ADM.Quantum.TorusAtlas.Clip.Defect
