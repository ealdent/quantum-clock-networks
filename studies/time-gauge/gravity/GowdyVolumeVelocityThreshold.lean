import GowdyVolumeVelocityDisplace
import GowdyVolumeWaveCDF
import GowdyVolumeCausal

/-! # Clock discrimination without log area or scale moments -/
noncomputable section
namespace ADM.Gowdy.VolumeVelocity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
variable {X Y U V : Data G} {f g : ℝ →ᵇ ℂ}

variable {x : Kin E} {a b r : ℝ}

private theorem characteristic (x : Kin E) (p t : ℝ) :
    ⟪x,observe G (weight G (wave p)) t x⟫_ℂ =
      ⟪(frame G t x).val,ArealFree.W 0 p (frame G t x).val⟫_ℂ := by
  rw [← (chart G t).inner_map_map x,wave_observe]
  rfl

theorem translate (h : ∀ u, ‖left (u+r) (frame G b x).val‖^2 =
    ‖left u (frame G a x).val‖^2) :
    (⟪x,increment G a b x⟫_ℂ).re = r * ‖x‖^2 := by
  let z := (frame G a x).val
  let g := fun p => ⟪z,ArealFree.W 0 p z⟫_ℂ
  have hg : Continuous g := by
    have hs : Continuous (fun p : ℝ => ((0:ℝ),p,z)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hv := (ArealFree.W_joint (E := Fibre E F)).comp hs
    have hc := (continuous_const (y := z)).inner (𝕜 := ℂ) hv
    exact hc
  have hd := (hasDerivAt_const (0:ℝ) x).inner ℂ (difference_derivative G a b x)
  simp only [inner_sub_right,inner_zero_left,sub_self,add_zero,characteristic,VolumeWaveCDF.wave_eq h,
    inner_smul_right] at hd
  have he : Complex.I * ⟪x,increment G a b x⟫_ℂ =
      (r:ℂ)*Complex.I*g 0 := hd.unique (phase_difference r g hg)
  have hz : g 0 = ⟪x,x⟫_ℂ := by
    change ⟪z,ArealFree.W 0 0 z⟫_ℂ = _
    rw [ArealFree.W_shift,History.shift_zero]
    exact (chart G a).inner_map_map x x
  rw [hz,mul_comm (r:ℂ),mul_assoc] at he
  rw [mul_left_cancel₀ Complex.I_ne_zero he, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex,inner_self_eq_norm_sq]

theorem threshold (hab : a < b) (hx : x ≠ 0) :
    ∃ u, ‖left u (frame G b x).val‖^2 < ‖left u (frame G a x).val‖^2 := by
  by_contra! h
  have he : ∀ u, ‖left (u+0) (frame G b x).val‖^2 = ‖left u (frame G a x).val‖^2 := by
    intro u
    have hm := VolumeCausal.no_retreat G hab.le u (frame G a x)
    rw [move_frame] at hm
    rw [add_zero]
    exact le_antisymm hm (h u)
  have hp := increment_pos G hab hx
  rw [translate G he,zero_mul] at hp
  exact lt_irrefl _ hp

theorem upper_test (hab : a < b)
    (hp : ∃ t ∈ Icc a b, VolumeMult.top G (frame G t x) ≠ frame G t x) :
    ∃ u, ‖left u (frame G a x).val‖^2 <
      ‖left (u+4/3*(b-a)) (frame G b x).val‖^2 := by
  by_contra! h
  have he : ∀ u, ‖left (u+4/3*(b-a)) (frame G b x).val‖^2 =
      ‖left u (frame G a x).val‖^2 := by
    intro u
    have hm := VolumeCausal.forward G hab.le u (frame G a x)
    rw [move_frame] at hm
    exact le_antisymm (h u) hm
  exact (increment_lt G hab hp).ne (translate G he)

theorem strict_cone (hinj : ∀ᵐ t : ℝ, Function.Injective (G.B t))
    (hab : a < b) (hx : x ≠ 0) :
    ∃ u, ‖left u (frame G a x).val‖^2 <
      ‖left (u+4/3*(b-a)) (frame G b x).val‖^2 :=
  upper_test G hab (VolumeSaturation.top_ne_self G hinj hab hx)

#print axioms translate
#print axioms threshold
#print axioms upper_test
#print axioms strict_cone

end ADM.Gowdy.VolumeVelocity
