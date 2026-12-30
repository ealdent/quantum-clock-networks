import TorusMotionDerivative
import TorusMotionTail
import TorusMotionSlotsSeries

/-! # A common chart for all moving homogeneous comparisons -/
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

open TorusAtlas.Clip (domain)

/-- No momentum or translation constraint is required of comparison labels.
All sufficiently small positive window radii work. -/
theorem small_windows (u : Atlas s c) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Window u a ∧ WaveBounds u a := by
  obtain ⟨K,h⟩ := fiber u
  have hk := zero_lt_one.trans_le h.unit
  obtain ⟨D,_,hD⟩ := derivative u
  obtain ⟨r,hr,h₁⟩ := Metric.mem_nhds_iff.mp
    (u.near.and (h.absorbed.and (h.free.and hD)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with a ha har
  have ha₀ : 0 < a := ha
  have he (d : Input) (hd : d ∈ domain s a) :=
    h₁ (Metric.closedBall_subset_ball (show a < r from har) hd)
  have w : Window u a := ⟨ha₀,fun _ hx => (he _ hx).1⟩
  refine ⟨w,wave_bounds w (hk.trans_le (le_max_left K D))
    (fun d hx => (he d hx).2.1.pos) (fun d hx => ?_) (fun d hx => ?_)
    (slot_bounds w hk fun d hx => (he d hx).2.1) ?_⟩
  · exact (he d hx).2.1.gradient.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · exact (he d hx).2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (Real.sqrt_nonneg _) (H2_nonnegative _)))
  · intro d hx v hv hn
    exact ((he d hx).2.2.2 v hv hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.sqrt_nonneg _)) (size_nn _))

theorem valid_window (u : Atlas s c) : ∃ a, Window u a ∧ WaveBounds u a :=
  (small_windows u).exists

#print axioms small_windows
#print axioms valid_window

end ADM.Quantum.Motion
