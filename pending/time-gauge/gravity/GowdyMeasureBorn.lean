import GowdyProduct
import GowdyWeyl
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # Position probabilities in a complex L² space

The Born weight of any vector is finite. On a fixed measurable set the
weight is continuous in the L² norm, by contraction under restriction. -/
noncomputable section
namespace ADM.Gowdy.Position
open MeasureTheory ProbabilityTheory Set Filter Weyl Product
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1200000

section General
variable {α : Type} [MeasurableSpace α] {μ : Measure α}

def born (f : Lp ℂ 2 μ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal (‖f x‖^2))

theorem born_univ (f : Lp ℂ 2 μ) : born f univ = ENNReal.ofReal (‖f‖^2) := by
  have hi : Integrable (fun x => ‖f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  have he : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
    apply Complex.ofReal_injective
    calc
      _ = ⟪f,f⟫_ℂ := by
        rw [← integral_complex_ofReal,L2.inner_def]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).symm
      _ = _ := by rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [born,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => sq_nonneg _)),he]

theorem born_probability (f : Lp ℂ 2 μ) (hn : ‖f‖ = 1) : IsProbabilityMeasure (born f) := by
  rw [isProbabilityMeasure_iff,born_univ,hn,one_pow,ENNReal.ofReal_one]

def mask {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hs).toLp _

theorem mask_ae {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ⇑(mask hs f) =ᵐ[μ] s.indicator ⇑f := ((Lp.memLp f).indicator hs).coeFn_toLp

theorem mask_continuous {s : Set α} (hs : MeasurableSet s) :
    Continuous (mask (μ := μ) hs) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (mask hs f) (mask hs g),Lp.coeFn_sub f g,mask_ae hs f,mask_ae hs g]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄]
  by_cases hx : x ∈ s <;> simp [hx]

theorem born_apply (f : Lp ℂ 2 μ) {s : Set α} (hs : MeasurableSet s) :
    born f s = ENNReal.ofReal (‖mask hs f‖^2) := by
  rw [← born_univ,born,born,withDensity_apply _ hs,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [mask_ae hs f] with x hx
  by_cases hxs : x ∈ s <;> simp [hx,hxs]

theorem born_continuous {s : Set α} (hs : MeasurableSet s) :
    Continuous (fun f : Lp ℂ 2 μ => born f s) := by
  simp_rw [born_apply _ hs]
  exact ENNReal.continuous_ofReal.comp ((mask_continuous hs).norm.pow 2)
end General

def h : Vacuum H := ⟨vacuum,vacuum_norm⟩

instance born_vacuum : IsProbabilityMeasure (born vacuum) :=
  born_probability _ vacuum_norm

instance born_unitary (V : Op H) : IsProbabilityMeasure (born (V vacuum)) :=
  born_probability _ ((V.norm_map _).trans vacuum_norm)

def base : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => born vacuum)

instance base_probability : IsProbabilityMeasure base := by unfold base; infer_instance

theorem coordinate (i : ℕ) : MeasurePreserving (fun x => x i) base (born vacuum) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => born vacuum) i

#print axioms born_probability
#print axioms born_continuous
#print axioms base_probability
end ADM.Gowdy.Position
