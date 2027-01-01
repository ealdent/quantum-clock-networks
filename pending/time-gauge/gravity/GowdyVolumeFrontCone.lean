import GowdyVolumeFrontPath

/-! # The improved finite cone on both signed half-lines

For unit packet norm the excess speed D costs at most D divided by
π times the distance of the carrier from zero, per unit log area.
The estimate with the smaller explicit deficit is also available.
-/
noncomputable section
namespace ADM.Gowdy.VolumeFront
open History Filter MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumeCurrent VolumePack
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {a b t c s D R : ℝ}

variable {r : ℝ} (A : Model E)

theorem integrated (hab : a ≤ b) (h : Endpoint s r) (hx : OnInterval s x)
    {v : ℝ → ℝ} (hv : Continuous v) (hp : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hc : ∀ t ∈ Icc a b, ∀ y : E, v t * r^2 * ‖y‖^2 ≤ (⟪y,A.C t y⟫_ℂ).re) (c : ℝ) :
    below A x b (c + 3/4*(b-a) + ∫ t in a..b, v t) ≤ below A x a c +
      (∫ t in a..b, v t) * (deficit |r| * ‖x‖^2) := by
  let q (t : ℝ) := c + 3/4*(t-a) + ∫ u in a..t, v u
  have hq (t : ℝ) : HasDerivAt q (3/4 + v t) t := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable a t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
    exact ((((hasDerivAt_id' t).sub_const a).const_mul (3/4)).const_add c |>.add hd).congr_deriv
      (by ring)
  have he := path A hab h hx (q := q) (v := v) (fun t _ => hq t) hp hc
  have h₀ : q a = c := by simp [q]
  have h₁ : q b - q a - 3/4*(b-a) = ∫ t in a..b, v t := by rw [h₀]; unfold q; ring
  rwa [h₁,h₀] at he

theorem cone_exact (hab : a ≤ b) (h : Endpoint s r) (hx : OnInterval s x)
    (hD : 0 ≤ D) (hc : Floor A a b (D*r^2)) (c : ℝ) :
    below A x b (c + (3/4+D)*(b-a)) ≤ below A x a c +
      (b-a) * D * (deficit |r| * ‖x‖^2) := by
  have hu := integrated A hab h hx (v := fun _ => D) continuous_const (fun _ _ => hD) hc c
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  rwa [show c + (3/4+D)*(b-a) = c + 3/4*(b-a) + (b-a)*D by ring]

theorem cone_signed (hab : a ≤ b) (h : Endpoint s r) (hx : OnInterval s x) (hn : ‖x‖ = 1)
    (hD : 0 ≤ D) (hc : Floor A a b (D*r^2)) (c : ℝ) :
    below A x b (c + (3/4+D)*(b-a)) ≤ below A x a c + (b-a)*D/(Real.pi*|r|) := by
  have hu := cone_exact A hab h hx hD hc c
  rw [hn,one_pow,mul_one] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (deficit_le (endpoint_nonzero h))
    (mul_nonneg (sub_nonneg.mpr hab) hD)

theorem cone (hab : a ≤ b) (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ = 1)
    (hD : 0 ≤ D) (hc : Floor A a b (D*s^2)) (c : ℝ) :
    below A x b (c + (3/4+D)*(b-a)) ≤ below A x a c + (b-a)*D/(Real.pi*s) := by
  have h := cone_signed A hab (Or.inl ⟨hs,rfl⟩) hx hn hD hc c
  rwa [abs_of_pos hs] at h


#print axioms integrated
#print axioms cone_exact
#print axioms cone_signed
#print axioms cone
end ADM.Gowdy.VolumeFront
