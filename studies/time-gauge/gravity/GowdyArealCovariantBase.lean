import GowdyArealEnergy
import GowdyArealFourier
import GowdyArealHilbertFibre

/-! # Energy and time on both momentum half-lines -/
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

theorem point_phase (σ : Bool) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (d : ℝ) :
    -(d / m * (sign σ * rad m k)^2 / 2) = -d * (k - 0/2) := by
  have he := energy_rad σ hm hk
  calc
    _ = -d * ArealEnergy.energy m (sign σ * rad m k) := by unfold ArealEnergy.energy; ring
    _ = _ := by rw [he]; ring

theorem energy_phase (σ : Bool) {m : ℝ} (hm : 0 < m) (d : ℝ) (V : Op E)
    (x : Kin E) :
    encode σ m (ArealHilbert.pair V (d/m) x) =
      lift V (W 0 (-d) (encode σ m x)) := by
  have h : ∀ᵐ p ∂(volume : Measure ℝ),
      ArealHilbert.pair V (d/m) x p =
      Weyl.phase (-(d/m * p^2/2)) • V (x p) := by
    refine (U_ae (d/m) (lift V x)).trans ?_
    filter_upwards [lift_ae V x] with p hp
    rw [hp]
  apply Lp.ext
  refine (encode_ae σ hm _).trans ?_
  refine EventuallyEq.trans ?_ (lift_ae _ _).symm
  filter_upwards [W_ae 0 (-d) (encode σ m x), encode_ae σ hm x,rad_ae σ hm h]
    with k hw hx hk
  rw [hw,sub_zero,hx]
  by_cases hpos : 0 < k
  · rw [if_pos hpos,if_pos hpos,hk hpos,point_phase σ hm hpos,map_smul,map_smul,smul_comm]
  · rw [if_neg hpos,if_neg hpos,smul_zero,map_zero]

variable [CompleteSpace E]

/-- A Naimark dilation with two sign channels. -/
def display (σ : Bool) (m : ℝ) (x : Kin E) :=
  ArealFourier.fourier.symm (encode σ m x)

theorem display_evolved (σ : Bool) {m : ℝ} (hm : 0 < m) (d : ℝ) (V : Op E)
    (x : Kin E) :
    display σ m (ArealHilbert.pair V (d/m) x) = lift V (shift d (display σ m x)) := by
  unfold display
  rw [energy_phase σ hm,ArealFourier.inverse_lift,ArealFourier.inverse_W,neg_neg,W_shift]

theorem display_norm (σ : Bool) {m : ℝ} (hm : 0 < m) (d : ℝ) (V : Op E)
    (x : Kin E) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      ‖display σ m (ArealHilbert.pair V (d/m) x) q‖ = ‖display σ m x (q-d)‖ := by
  rw [display_evolved σ hm]
  filter_upwards [lift_ae V (shift d (display σ m x)),shift_ae d (display σ m x)]
    with q h h'
  rw [h,h',LinearIsometryEquiv.norm_map]

#print axioms point_phase
#print axioms energy_phase
#print axioms display_evolved
#print axioms display_norm

end ADM.Gowdy.ArealCovariant
