import GowdyVolumeVelocityWave

/-! # Exact area change on an invariant domain -/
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

variable (a b : ℝ) (x : Kin E)

/-- The accumulated Heisenberg velocity. -/
def increment : Kin E := ∫ t in a..b, observe G (speed G) t x

private def twist (p : ℝ) : Kin E :=
  ∫ t in a..b, observe G (weight G (wave p) * speed G) t x

private theorem twist_cont : Continuous (twist G a b x) := by
  have h : Continuous (fun z : ℝ × ℝ => frame G z.2 x) := by
    have hf : Continuous (fun z : ℝ × ℝ => (z.2,x)) := continuous_snd.prodMk continuous_const
    have hz := (frame_joint G).comp hf
    exact hz
  have hs := (speed G).continuous.comp h
  have hm := (wave_joint G).comp (continuous_fst.prodMk hs)
  have hh := (unframe_joint G).comp (continuous_snd.prodMk hm)
  have ht : Continuous (Function.uncurry fun p t =>
      observe G (weight G (wave p) * speed G) t x) := hh
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) ht a b

private theorem difference (p : ℝ) :
    observe G (weight G (wave p)) b x - observe G (weight G (wave p)) a x =
      ((p:ℂ)*Complex.I) • twist G a b x p := by
  rw [← integrated G (wave_deriv p),weight_smul,twist,
    ← intervalIntegral.integral_smul]
  simp only [observe,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]

theorem difference_derivative :
    HasDerivAt (fun p => observe G (weight G (wave p)) b x -
      observe G (weight G (wave p)) a x) (Complex.I • increment G a b x) 0 := by
  have he : twist G a b x 0 = increment G a b x := by
    rw [twist,wave_zero,weight_one,one_mul,increment]
  have ht := ((twist_cont G a b x).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  rw [he] at ht
  rw [hasDerivAt_iff_tendsto_slope]
  refine (ht.const_smul Complex.I).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 from hp)
  simp only [slope_def_module,difference,Complex.ofReal_zero,zero_mul,zero_smul,sub_zero,
    ← Complex.coe_smul p⁻¹,Complex.ofReal_inv,smul_smul,← mul_assoc,inv_mul_cancel₀ h,one_mul]

/-- Exact displacement of log area. In particular the domain is independent of the reading. -/
theorem area_transport (y : Kin E) :
    Area G a x y ↔ Area G b x (y + increment G a b x) := by
  rw [area_iff,area_iff]
  have h := difference_derivative G a b x
  constructor
  · intro ha
    have hd := ha.fun_add h
    simp only [add_sub_cancel,smul_add] at hd ⊢
    exact hd
  · intro hb
    have hd := hb.fun_sub h
    simp only [sub_sub_cancel,smul_add,add_sub_cancel_right] at hd
    exact hd

theorem area_domain :
    (∃ y, Area G a x y) ↔ ∃ y, Area G b x y := by
  refine ⟨fun ⟨y,h⟩ => ⟨_,(area_transport G a b x y).mp h⟩,?_⟩
  exact fun ⟨z,h⟩ => ⟨_,(area_transport G b a x z).mp h⟩

#print axioms increment
#print axioms difference_derivative
#print axioms area_transport
#print axioms area_domain

end ADM.Gowdy.VolumeVelocity
