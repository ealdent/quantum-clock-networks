import TorusMovingStrong
import TorusMovingScalarBounds
import TorusMovingKinetic
import TorusMovingCurv

/-! # The upper bound before eliminating the complementary momentum -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Coord frame)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε K : ℝ} {u : Atlas s c}

namespace Upper

theorem shear_sum (v : Coord) : (∑ i, v.1 i ^ 2) ≤ M (frame v)^2 := by
  rw [M_sq,TorusAtlas.frame_pair,TorusAtlas.coordPair]
  simp only [sq]
  exact le_add_of_nonneg_right (tsum_nonneg fun i => mul_self_nonneg (LatticeAtlas.coefficient v.2 i))

theorem shear_frames (d z : Input) :
    shearGap d z ≤ M (displacement d z)^2 + M (free d z)^2 := by
  rw [shearGap,Finset.sum_add_distrib]
  exact add_le_add (shear_sum (d.2.1-z.2.1)) (shear_sum (d.2.2-z.2.2))

theorem first_le (d z : Input) : H1 (displacement d z) ≤ strength d z :=
  (Strong.h1_le _).trans (Strong.displacement_le _ _)

theorem principalK (b : Gauge u) :
    ∀ᶠ p in 𝓝 (diagonal s),
      |Kinetic b p.1 p.2| ≤ 1620 * M (momentum u p.1 p.2)^2 := by
  filter_upwards [(continuous_snd.tendsto (diagonal s)).eventually
    (Kinetic.near b one_pos)] with p h
  have hq := gauge_entry (m:=1/256000) (by norm_num) h.q
  let B := momentum u p.1 p.2
  exact (weighted_bound hq h.abs B B).trans_eq (by dsimp only [B]; ring)

theorem principalR (b : Gauge u) :
    ∀ᶠ p in 𝓝 (diagonal s),
      |Curv.gap b p.1 p.2| ≤ H1 (displacement p.1 p.2)^2 := by
  filter_upwards [Curv.bounds b (by norm_num : (0:ℝ) < 1/2)] with p h
  let X := displacement p.1 p.2
  have hv : G X ^ 2 ≤ H1 X ^ 2 :=
    pow_le_pow_left₀ (G_nonneg _) (le_add_of_nonneg_left (M_nonneg X)) 2
  change G X^2/8 - 1/2*H1 X^2 ≤ -Curv.gap b p.1 p.2 ∧
    -Curv.gap b p.1 p.2 ≤ G X^2/2 + 1/2*H1 X^2 at h
  change |Curv.gap b p.1 p.2| ≤ H1 X^2
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,hv,sq_nonneg (G X)]

end Upper

/-- Includes the five homogeneous positions and all five conjugate momenta. -/
theorem shear_strength (d z : Input) : shearGap d z ≤ strength d z ^ 2 := by
  have hx : M (displacement d z) ≤ H2 (displacement d z) :=
    (le_add_of_nonneg_right (G_nonneg _)).trans (Strong.h1_le _)
  refine (Upper.shear_frames d z).trans ?_
  rw [strength,add_sq]
  linarith only [pow_le_pow_left₀ (M_nonneg _) hx 2,
    mul_nonneg (H2_nonnegative (displacement d z)) (M_nonneg (free d z))]

/-- The nonprincipal contributions cost one spatial derivative of the
metric. This comparison does not require equality of scale or a momentum
equation. -/
theorem remainder_error (b : Gauge u) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s),
      |remainder b p.1 p.2 - (Kinetic b p.1 p.2 - Curv.gap b p.1 p.2)| ≤
        ε * H1 (displacement p.1 p.2) *
          (H1 (displacement p.1 p.2) + 2*M (momentum u p.1 p.2)) := by
  filter_upwards [mixed_small b he,rest_small b he,
    (continuous_snd.tendsto (diagonal s)).eventually (wind_jet_small b
      (by positivity : 0 < ε/81))] with p hm hr hw
  let X := displacement p.1 p.2
  let B := momentum u p.1 p.2
  have hm' : |avg (pair (mixed b p.1 p.2) B)| ≤ ε * H1 X * M B :=
    (M_cs _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (G_nonneg _)).trans hm) (M_nonneg _))
  have hr' : |movingRest b p.1 p.2| ≤ ε * H1 X ^ 2 :=
    hr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (M_nonneg X) (le_add_of_nonneg_right (G_nonneg X)) 2) he.le)
  have hw' := Shift.strong hw.1 hw.2 X B
  rw [remainder,← Kinetic]
  change |_ + avg (pair (mixed b p.1 p.2) B) + movingRest b p.1 p.2 +
      avg (pair B (lie chart (wind b p.2) X)) - _| ≤ ε * H1 X * (H1 X + 2*M B)
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hm').1,(abs_le.mp hr').1,(abs_le.mp hw').1]
  · linarith only [(abs_le.mp hm').2,(abs_le.mp hr').2,(abs_le.mp hw').2]

#print axioms Upper.principalK
#print axioms Upper.principalR
#print axioms shear_strength
#print axioms remainder_error
end ADM.Quantum.Motion.Moving
