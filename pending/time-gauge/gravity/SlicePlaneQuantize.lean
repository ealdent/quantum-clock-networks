import SlicePlaneBase

/-! # Angular integration commutes with full anti-Wick quantization -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Plane
open Pair Quantum MeasureTheory
open scoped InnerProduct Real
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (turn)
open AntiWick.Infinite (neutral Space End component operator operator_inner operator_norm
  operator_selfAdjoint AllMode analyze law weak_integrable)
open AntiWick.Infinite.Packet (circle circle_continuous circle_bound turn_continuous)
variable {s c a h t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1800000

variable {f : Labels → ℝ} {C : ℝ}

/-- Weak integration commutes with quantization of any uniformly bounded
jointly measurable family. Only the given angular average is required. -/
theorem quantize_arc {r : ℝ → Labels → ℝ} {D : ℝ}
    (hm : Measurable (fun p : Labels × ℝ => r p.2 p.1))
    (hr : ∀ t z, |r t z| ≤ D)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ C)
    (hv : ∀ z, f z = (2*π)⁻¹ * ∫ t in Ioc 0 (2*π), r t z) :
    Mean (fun t => operator (r t) (hm.comp (measurable_id.prodMk measurable_const)) (hr t))
      (operator f hf hb) := by
  intro u v
  let k : Labels → ℂ := fun z => conj (analyze AllMode u z) * analyze AllMode v z
  have hk : Integrable k (law AllMode) := by
    simpa only [Complex.ofReal_one,mul_one] using
      (weak_integrable (ι:=AllMode) (fun _ => (1:ℝ)) measurable_const (C:=1)
        (fun _ => by simp) u v)
  let m := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  let F : Labels → ℝ → ℂ := fun z t => k z * (r t z : ℂ)
  have hin : Integrable (Function.uncurry F) ((law AllMode).prod m) := by
    have hc := Complex.continuous_ofReal.measurable.comp hm
    refine ((hk.norm.comp_fst m).mul_const D).mono'
      ((hk.comp_fst m).aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with p
    change ‖k p.1 * (r p.2 p.1 : ℂ)‖ ≤ ‖k p.1‖ * D
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact hr _ _
  simp only [operator_inner]
  have e : ∀ z (r : ℝ), conj (analyze AllMode u z) * (r:ℂ) * analyze AllMode v z =
      k z * (r:ℂ) := fun z r => mul_right_comm _ _ _
  simp only [e]
  change Arc (fun t => ∫ z, F z t ∂law AllMode)
    (∫ z, k z * ((f z):ℂ) ∂law AllMode)
  refine ⟨hin.integral_prod_right,?_⟩
  change _ = (2*π)⁻¹ • ∫ t, ∫ z, F z t ∂law AllMode ∂m
  rw [← integral_integral_swap hin,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  unfold F m
  rw [hv,
    integral_const_mul,integral_complex_ofReal,Complex.ofReal_mul,Complex.real_smul]
  ring
#print axioms quantize_arc

/-- The bounded anti-Wick map preserves circle averages, including matrix
elements between states of different total momentum. -/
theorem quantize (j : I) (hf : Continuous f) (hb : ∀ y, |f y| ≤ C) :
    Mean (fun t => operator (fun z => f (turn (AntiWick.Infinite.component j) t z))
      (hf.comp ((turn_continuous j).comp
        (continuous_id.prodMk (continuous_const (y:=t))))).measurable
      (fun _ => hb _))
    (operator (circle j f) (circle_continuous j hf).measurable (circle_bound j hb)) := by
  refine quantize_arc (r:=fun t z => f (turn (AntiWick.Infinite.component j) t z))
    (hf.comp (turn_continuous j)).measurable (D:=C) (fun _ _ => hb _) _ _ ?_
  intro z
  rw [circle,intervalIntegral.integral_of_le Real.two_pi_pos.le]
#print axioms quantize

end Plane

end ADM.Slice
