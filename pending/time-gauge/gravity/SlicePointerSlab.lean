import SlicePointerRates
import SlicePlaneSlab

/-! # Reading the *unprojected product* of the two slab operators on physical states -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Quantum Filter Set
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (meter speed speed_pos)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open Sharp.Free (path)
open TorusUnitary (Path)
open NeutralPoint (gain gain_pos)
open LocalForm (metric metric_self)
open Restart (atSlice Near)
variable {s c a p ε T h r t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
attribute [local instance] Quantum.TorusUnitary.Path.realE

open AntiWick.Infinite (Space)
open Plane (Reads Slab)
local notation "J" => neutral.subtypeₗᵢ

variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {b d e : ℝ} {f g : ℝ → ℝ} {Y Z : Op Space}

/-- No intermediate projection: the product inside this matrix element
is the full-space product of the slab operators. -/
theorem slab_signal (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hy : Reads β ρ w h r f Y) (hz : Reads β ρ w h t g Z) (v : ↥neutral) :
    ((gain s a r * gain s a t : ℝ) : ℂ) * ⟪J v,(Y*Z-Z*Y) (J v)⟫_ℂ =
      (2:ℂ) * Complex.I * (signal β ρ w h r t ((path β ρ w h).U h⁻¹ 0 r v) : ℂ) := by
  rw [hy.product hf hg hz,(J).inner_map_map]
  exact signal_metric β ρ w h r t v

/-- The state is physically prepared at r. Moving it back to the origin is
only for expressing the Heisenberg-picture comparison. -/
def incident (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (p h r q : ℝ) : ↥neutral :=
  (path β ρ w h).U h⁻¹ r 0 (input a ρ p h q)

theorem incident_unit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (p h r q : ℝ) : ‖J (incident β ρ w p h r q)‖ = 1 := by
  rw [LinearIsometry.norm_map,incident,Path.U_norm,unit_input]

def slabForm (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (p h r : ℝ) (Y Z : Op Space) : ℝ :=
  ∫ q in (0:ℝ)..1,
    (⟪J (incident β ρ w p h r q),(Y*Z-Z*Y) (J (incident β ρ w p h r q))⟫_ℂ).im

theorem slab_frequency (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hy : Reads β ρ w h r f Y) (hz : Reads β ρ w h t g Z) (p : ℝ) :
    gain s a r * gain s a t * slabForm β ρ w p h r Y Z =
      4 * (direct β ρ w h r t p - 1/2) := by
  have he (q : ℝ) :
      gain s a r * gain s a t *
        (⟪J (incident β ρ w p h r q),(Y*Z-Z*Y) (J (incident β ρ w p h r q))⟫_ℂ).im =
        2 * signal β ρ w h r t (input a ρ p h q) := by
    have eq := congrArg Complex.im (slab_signal hf hg hy hz (incident β ρ w p h r q))
    rw [Complex.im_ofReal_mul] at eq
    simpa [incident,Path.U_inverse] using eq
  rw [slabForm,← intervalIntegral.integral_const_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change 2 * mixed β ρ w h r t p = _
  rw [← (direct_law β ρ w h r t p).2]
  ring

/-- An equivalent finite setting test of the same integrated matrix element.
The pulse strength is the only amplification factor. -/
theorem slab_boost (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hy : Reads β ρ w h r f Y) (hz : Reads β ρ w h t g Z) (p : ℝ) :
    a*p/h * (gain s a r * gain s a t * slabForm β ρ w p h r Y Z) =
      4 * (boosted β ρ w h r t p - 1/2) := by
  rw [slab_frequency hf hg hy hz]
  linarith only [amplification β ρ w h r t p]

theorem slab_null (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hy : Reads β ρ w h r f Y) (hz : Reads β ρ w h t g Z) (p : ℝ)
    (hc : Commute Y Z) :
    direct β ρ w h r t p = 1/2 ∧ boosted β ρ w h r t p = 1/2 := by
  have he : slabForm β ρ w p h r Y Z = 0 := by
    simp [slabForm,hc.eq]
  have hd := slab_frequency hf hg hy hz p
  have hb := slab_boost hf hg hy hz p
  rw [he,mul_zero] at hd
  rw [he,mul_zero,mul_zero] at hb
  constructor <;> linarith only [hd,hb]

#print axioms slab_signal
#print axioms incident_unit
#print axioms slab_frequency
#print axioms slab_boost
#print axioms slab_null
end ADM.Slice.Pointer
