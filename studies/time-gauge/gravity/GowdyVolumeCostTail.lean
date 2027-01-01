import GowdyVolumeCostGap

/-! # A bound on the unused scalar action from three probability tails -/
noncomputable section
namespace ADM.Gowdy.VolumeCost
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} {x z w : Kin E} {R a b l r t : ℝ} (d e : Cut A)

theorem band_cost (hab : a ≤ b) (hlr : l ≤ r)
    (he : ∀ t ∈ Icc a b, d.amount t ≤ e.amount t)
    (hR : 0 ≤ R) (hx : Band R x) (hn : ‖x‖ ≤ 1) :
    (e.action a b - d.action a b) * (below d.model x b r - below d.model x a l) ≤
      (r-l) * R^2 := by
  obtain ⟨w,hw,hb,hk⟩ := multiply hR hx
  exact (VolumeCost.residence d e hab hlr he hR hx hw hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hk.trans (mul_le_of_le_one_right hR hn)) 2) (sub_nonneg.mpr hlr))

theorem tail_cost (hab : a ≤ b) (hlr : l ≤ r)
    (he : ∀ t ∈ Icc a b, d.amount t ≤ e.amount t)
    (hR : 0 ≤ R) (hn : ‖x‖ ≤ 1) :
    (e.action a b - d.action a b) *
      (below d.model x b r - below d.model x a l - 4 * ‖x - cut R x‖) ≤ (r-l)*R^2 := by
  have hy := (cut_le R x).trans hn
  refine le_trans ?_ (band_cost d e hab hlr he hR (cut_band R x) hy)
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (action_le d e hab he))
  linarith only [(abs_le.mp (below_difference d.model hn hy b r)).2,
    (abs_le.mp (below_difference d.model hn hy a l)).1]

theorem action_cost (hab : a ≤ b) (hlr : l ≤ r)
    (he : ∀ t ∈ Icc a b, d.amount t ≤ e.amount t)
    (hR : 0 ≤ R) (hn : ‖x‖ = 1) (hk : ‖x - cut R x‖ < 1/16)
    (hl : below d.model x a l < 1/8) (hr : ‖right r (slice d.model b x)‖^2 < 1/8) :
    |e.action a b - d.action a b| ≤ 2*(r-l)*R^2 := by
  have hd := sub_nonneg.mpr (action_le d e hab he)
  have ha := below_add d.model x b r
  rw [hn] at ha
  have hh : 1/2 ≤ below d.model x b r - below d.model x a l - 4 * ‖x - cut R x‖ :=
    by linarith only [ha,hk,hl,hr]
  rw [abs_of_nonneg hd]
  linarith only [(mul_le_mul_of_nonneg_left hh hd).trans (tail_cost d e hab hlr he hR hn.le)]

#print axioms band_cost
#print axioms tail_cost
#print axioms action_cost

end ADM.Gowdy.VolumeCost
