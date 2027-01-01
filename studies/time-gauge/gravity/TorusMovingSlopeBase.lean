import TorusMovingFlowJet
import TorusMovingAxis

/-! # A two-sided slope estimate for a spatial direction in the strong chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open LatticeCharge (Site idx)
open TorusAtlas (Atlas weaken shearUnit wave)
open TorusAtlas.Clip (Window domain)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c}
  {d z v : Input} {γ : ℝ → Input}

private theorem slope_shear (d z v : Input) (r : ℝ) :
    shearGap (d + r • v) z =
      shearGap d z + r * (∑ j, gapRate d z v 0 j) + shearGap (d + r • v) d := by
  simp only [shearGap,gapRate,qGap,pGap,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    Prod.snd_zero,Prod.fst_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem slope_expand (ha : 0 ≤ a) (hd : d ∈ domain s a) : d ∈ domain s (2*a) :=
  Metric.closedBall_subset_closedBall (by linarith) hd

private theorem slope_step (hd : d ∈ domain s a) (hn : ‖v‖ ≤ 1) {r : ℝ} (hr : |r| ≤ a) :
    d + r • v ∈ domain s (2*a) := by
  rw [domain,Metric.mem_closedBall] at hd ⊢
  refine (dist_triangle _ d _).trans ?_
  rw [dist_eq_norm (d + r • v),add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have h : |r| * ‖v‖ ≤ |r| := mul_le_of_le_one_right (abs_nonneg _) hn
  linarith

namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- Exact increment of the strong-chart energy. Only the first derivative at
the unperturbed point needs the smooth detector identity. -/
theorem slope_increment (w : Window u a) (hd : d ∈ domain s a) (ht : |t| ≤ T)
    (hs : d.1 = s+t) (hv : v.1 = 0) (r : ℝ) :
    energy u (d + r • v) (γ t) = energy u d (γ t) +
      r * energyJet (detector u T ε γ) (weaken d) v + energy u (d + r • v) d := by
  rw [q.spatial_jet_at w hd ht hs hv]
  simp only [energy,gap,slope_shear d (γ t) v r,show (γ t).1 = d.1 from (q.scale_at ht).trans hs.symm,
    add_sub_right_comm d (r • v) (γ t),add_sub_cancel_left,map_add,map_smul,smul_eq_mul]
  ring

theorem slope_axis (w : Window u a) (hk : 1 ≤ K)
    (hu : ∀ d ∈ domain s (2*a), ∀ z ∈ domain s (2*a), d.1 = z.1 →
      0 ≤ energy u d z ∧ energy u d z ≤ K * strength d z ^ 2)
    (hd : d ∈ domain s a) (ht : |t| ≤ T) (hs : d.1 = s+t) (hv : v.1 = 0) (hn : ‖v‖ ≤ 1)
    (hb : ∀ r : ℝ, strength (d + r • v) d ≤ |r| * B)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ a) :
    r * |energyJet (detector u T ε γ) (weaken d) v| ≤ energy u d (γ t) + K * (r * B)^2 := by
  have step (x : ℝ) (hx : |x| = r) :
      0 ≤ energy u d (γ t) + x * energyJet (detector u T ε γ) (weaken d) v + K * (r * B)^2 := by
    have hy := slope_step hd hn (hx.le.trans hr')
    have hscale : (d + x • v).1 = d.1 := by simp [hv]
    have he := (hu _ hy _ (slope_expand w.pos.le (q.in_domain ht))
      (hscale.trans (hs.trans (q.scale_at ht).symm))).1
    rw [q.slope_increment w hd ht hs hv] at he
    refine he.trans (add_le_add le_rfl ((hu _ hy _ (slope_expand w.pos.le hd) hscale).2.trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hk)
    rw [← hx]
    exact pow_le_pow_left₀ (add_nonneg (add_nonneg (add_nonneg (M_nonneg _) (G_nonneg _))
      (J_nonneg _)) (M_nonneg _)) (hb x) 2
  rw [← abs_of_pos hr,← abs_mul,abs_le,abs_of_pos hr]
  constructor
  · linarith only [step r (abs_of_pos hr)]
  · linarith only [step (-r) ((abs_neg _).trans (abs_of_pos hr))]

#print axioms slope_increment
#print axioms slope_axis

end Segment

end ADM.Quantum.Motion.Moving
