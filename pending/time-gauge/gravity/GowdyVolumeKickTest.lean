import GowdyVolumeKickTestScalar

/-! # Maximal asymptotic distance between crossing projections

The two operators act on the same finite-regulator packet space.
They can be compared directly. An upper bound of one holds for any
two orthogonal projections, even when they do not commute.
-/

noncomputable section
namespace ADM.Gowdy.VolumeKickTest
open Filter Set MeasureTheory
open VolumeAdditive (action limit)
open VolumeSize (original shifted)
open VolumeRotor (lattice regulator)
open VolumeTrial (state state_norm)
open VolumeSequence
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
open VolumeCrossing (crossing)

section Events

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F G : VolumeSpectral.Family E) {S : Set ℝ} (hS : MeasurableSet S)

private theorem expected (x : E) :
    RCLike.re ⟪x,F.event hS x⟫_ℂ = ‖F.event hS x‖^2 := by
  have he := F.event_inner hS x (F.event hS x)
  rw [F.event_idem] at he
  rw [← he, inner_self_eq_norm_sq]

theorem probability_le {x : E} (hx : ‖x‖ = 1) :
    ‖F.event hS x‖^2 - ‖G.event hS x‖^2 ≤ ‖F.event hS - G.event hS‖ := by
  rw [← expected F hS x, ← expected G hS x, ← map_sub, ← inner_sub_right,
    ← ContinuousLinearMap.sub_apply]
  refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hx, one_mul]
  exact ((F.event hS - G.event hS).le_opNorm x).trans_eq (by rw [hx, mul_one])

theorem distance_le : ‖F.event hS - G.event hS‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.sub_apply, one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := sq_nonneg ‖x - (F.event hS x + G.event hS x)‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_add_right, map_add, expected, expected,
    norm_add_sq (𝕜 := ℂ)] at he
  rw [norm_sub_sq (𝕜 := ℂ)]
  linarith only [he]

end Events

variable {m : ℕ} [NeZero m] {δ η hbar t c : ℝ} {g : Weyl.H}
  {N : ℕ → ℕ} [∀ i, NeZero (N i)]

local notation "A" => fun n => regulator (N n) m δ η hbar
local notation "B" => fun n => VolumeMoving.physical (lattice (N n) m δ η hbar)

theorem Perfect.operator_limit (h : Perfect m δ η hbar t c g) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => ‖(crossing (A n) c).event (measurableSet_Iic (a := t)) -
      (crossing (B n) c).event (measurableSet_Iic (a := t))‖) atTop (𝓝 1) := by
  obtain ⟨ho, hm⟩ := h.crossing_limits hN
  have hd := ho.sub hm
  rw [sub_zero] at hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds
    (fun n => probability_le _ _ _ (h.input_unit (N n))) (fun _ => distance_le _ _ _)

theorem operator_gap (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η) (hℏ : 0 < hbar)
    (hN : Tendsto N atTop atTop) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ c : ℝ,
      Tendsto (fun n => ‖(crossing (A n) c).event (measurableSet_Iic (a := t)) -
        (crossing (B n) c).event (measurableSet_Iic (a := t))‖) atTop (𝓝 1) := by
  filter_upwards [strict hm hδ hη hℏ] with t ht c
  obtain ⟨_, h⟩ := of_gap ht c
  exact h.operator_limit hN

#print axioms probability_le
#print axioms distance_le
#print axioms Perfect.operator_limit
#print axioms operator_gap

end ADM.Gowdy.VolumeKickTest
