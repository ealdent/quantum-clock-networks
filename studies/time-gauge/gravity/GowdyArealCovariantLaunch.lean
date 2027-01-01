import GowdyArealCovariantSeed

/-! # Prepare the clock without specifying the scale or the radiation -/
noncomputable section
namespace ADM.Gowdy.ArealCovariant
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealEnergy
open ArealMass (M)
open Real
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealReadout (position position_ae)
open ArealNested
variable [CompleteSpace E]

def launch (f : Weyl.H) (x : Kin E) : Packet E := restore true (seed f x)

omit [CompleteSpace E] in
theorem launch_plus {f : Weyl.H} (hf : Positive f) (x : Kin E) :
    channel true (launch f x) = seed f x := by
  apply Lp.ext
  refine (channel_ae true _).trans ?_
  filter_upwards [seed_positive hf x,restore_ae true (seed f x)] with l hp hl
  unfold launch
  rw [hl]
  exact encode_decode true (mass_pos l) hp

omit [CompleteSpace E] in
theorem launch_minus (f : Weyl.H) (x : Kin E) :
    channel false (launch f x) = 0 := by
  apply Lp.ext
  refine (channel_ae false _).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [restore_ae true (seed f x)] with l hl
  unfold launch
  rw [hl]
  exact encode_decode_other false (mass_pos l) _

omit [CompleteSpace E] in
theorem launch_norm {f : Weyl.H} (hf : Positive f) (x : Kin E) :
    ‖launch f x‖ = ‖f‖ * ‖x‖ := by
  have h := channel_norm (launch f x)
  rw [launch_plus hf,launch_minus,seed_norm,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero] at h
  exact ((sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp h).symm

theorem launch_law {f : Weyl.H} (hf : Positive f) (x : Kin E) {S : Set ℝ}
    (hS : MeasurableSet S) :
    probability (launch f x) S = ENNReal.ofReal
      ((‖ArealWindow.event hS (ArealFourier.fourier.symm f)‖ * ‖x‖)^2) := by
  rw [probability_apply hS]
  change ENNReal.ofReal (‖event hS (position (channel true (launch f x)))‖^2 +
    ‖event hS (position (channel false (launch f x)))‖^2) = _
  rw [launch_plus hf,launch_minus,map_zero,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,seed_event,seed_norm]

#print axioms launch_plus
#print axioms launch_minus
#print axioms launch_norm
#print axioms launch_law

end ADM.Gowdy.ArealCovariant
