import GowdyVolumeFlowTail

/-! # Every logarithmic threshold is crossed in the signed theory -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

def slice (b : ℝ) : Op (Kin E) := ((history A).U 0 b).trans ArealFourier.fourier

theorem slice_apply (b : ℝ) (x : Kin E) :
    slice A b x = ArealFourier.fourier ((history A).U 0 b x) := rfl

theorem slice_zero (x : Kin E) : slice A 0 x = ArealFourier.fourier x := by
  rw [slice_apply,(history A).self]

theorem slice_cone {a b c d : ℝ} (hab : a ≤ b) (hd : d ≤ c + 3/4*(b-a)) (x : Kin E) :
    ‖left d (slice A b x)‖^2 ≤ ‖left c (slice A a x)‖^2 := by
  have h := cone_le A hab hd ((history A).U 0 a x)
  rw [(history A).comp] at h
  exact h

theorem slice_cone_right {a b c d : ℝ} (hab : a ≤ b) (hd : d ≤ c + 3/4*(b-a)) (x : Kin E) :
    ‖right c (slice A a x)‖^2 ≤ ‖right d (slice A b x)‖^2 := by
  have h := slice_cone A hab hd x
  have h₁ := partition c (slice A a x)
  have h₂ := partition d (slice A b x)
  rw [LinearIsometryEquiv.norm_map] at h₁ h₂
  linarith

theorem right_grows (c : ℝ) (x : Kin E) :
    Monotone (fun b => ‖right c (slice A b x)‖^2) :=
  fun _ _ h => slice_cone_right A h (by linarith) x

theorem left_zero (c : ℝ) (x : Kin E) :
    Tendsto (fun b => ‖left c (slice A b x)‖^2) atTop (𝓝 0) := by
  have h := (left_tail c (slice A 0 x)).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  exact slice_cone A hb (show c ≤ (c-3/4*b)+3/4*(b-0) by linarith) x

theorem right_zero (c : ℝ) (x : Kin E) :
    Tendsto (fun b => ‖right c (slice A b x)‖^2) atBot (𝓝 0) := by
  have h := ((right_tail c (slice A 0 x)).pow 2).comp tendsto_neg_atBot_atTop
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with b hb
  exact slice_cone_right A hb (show c+3/4*(-b) ≤ c+3/4*(0-b) by linarith) x

theorem right_full (c : ℝ) (x : Kin E) :
    Tendsto (fun b => ‖right c (slice A b x)‖^2) atTop (𝓝 (‖x‖^2)) := by
  have h := (tendsto_const_nhds (x := ‖x‖^2)).sub (left_zero A c x)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun b => by
    have p := partition c (slice A b x)
    rw [LinearIsometryEquiv.norm_map] at p
    dsimp only
    linarith)

#print axioms slice
#print axioms slice_apply
#print axioms slice_zero
#print axioms slice_cone
#print axioms slice_cone_right
#print axioms right_grows
#print axioms left_zero
#print axioms right_zero
#print axioms right_full

end ADM.Gowdy.VolumeFlow
