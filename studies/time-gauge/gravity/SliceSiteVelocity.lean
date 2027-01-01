import SliceSiteVelocityDerivative
import SliceTravelMeter

/-! Uniform bounds for the time derivative of the full operator in operator norm. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis eval)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels time time_eq time_mem data_mem)
open Sharp.Free.Clock (point)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

/-- The same classical price bounds every sector of the full quantization. -/
theorem pathFull_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h t : ℝ) : ‖(pathFull β ρ w h).H t‖ ≤ pathPrice w := by
  let K := clockK (atPlanck β h) ρ w t
  exact K.toProbe.norm_le.trans (le_max_right _ _)

theorem transport_price {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Path E) {h : ℝ} (hh : 0 < h) (Y : E →L[ℂ] E) (t : ℝ) :
    ‖velocity A h Y t‖ ≤ 2 * ‖A.H t‖ * ‖Y‖ / h := by
  rw [velocity,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),view_norm,← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) hh.le
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring)

/-- Uniform in the site, time, chart widths, frame and Planck parameter.
The formula denotes the actual derivative on the interior, and the
one-sided derivative along the clock interval at the endpoints. -/
theorem siteVelocity_bound (w : Window u a) (i k : I) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (h t : ℝ) (x : X),
      0 < h → h ≤ 1 → ‖siteVelocity β ρ w h t x i k‖ ≤ C / h := by
  obtain ⟨M,hM,hb⟩ := pointFull_uniform w i k
  have hp := pathPrice_pos w
  refine ⟨2 * pathPrice w * M + 2 * M + 1,by positivity,?_⟩
  intro β ρ h t x hh hu
  obtain ⟨hY,hE⟩ := hb β ρ h t x
  unfold siteVelocity
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (transport_price _ hh _ _) (mul_le_mul_of_nonneg_left hE
    (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have hH := pathFull_bound β ρ w h t
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 2))
    hY (norm_nonneg _) (by positivity)
  refine (add_le_add (div_le_div_of_nonneg_right hmul hh.le) le_rfl).trans ?_
  rw [le_div_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne']
  nlinarith

/-- A common modulus at every site and every pair of times,
including both endpoints of the clipped scale window. -/
theorem evolvedFull_lipschitz (w : Window u a) (i k : I) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (h : ℝ),
      0 < h → h ≤ 1 → ∀ (x : X) (r t : ℝ), |r| ≤ a → |t| ≤ a →
        ‖evolvedFull β ρ w h t x i k - evolvedFull β ρ w h r x i k‖ ≤ C / h * |t-r| := by
  obtain ⟨C,hC,hb⟩ := siteVelocity_bound w i k
  refine ⟨C,hC,fun β ρ h hh hu x r t hr ht => ?_⟩
  have he := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => evolvedFull β ρ w h z x i k)
    (f' := fun z => siteVelocity β ρ w h z x i k) (C := C/h)
    (fun _ hz => evolvedFull_derivWithin β ρ w h (abs_le.mpr hz) x i k)
    (fun z _ => hb β ρ h z x hh hu) (abs_le.mp hr) (abs_le.mp ht)
  rwa [Real.norm_eq_abs] at he

#print axioms pathFull_bound
#print axioms transport_price
#print axioms siteVelocity_bound
#print axioms evolvedFull_lipschitz
#print axioms evolvedFull_deriv
end ADM.Slice.NeutralPoint
