import GowdyMeasureBorn

/-! # Dividing by the reference wave function on each coordinate -/
noncomputable section
namespace ADM.Gowdy.Position
open MeasureTheory ProbabilityTheory Set Filter Product
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000


structure Chart {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  h : Vacuum (Lp ℂ 2 μ)
  full : ∀ᵐ x ∂μ, h.val x ≠ 0

namespace Chart
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (r : Chart μ)

instance born_ref : IsProbabilityMeasure (born r.h.val) :=
  born_probability _ r.h.property

instance born_op (U : Op (Lp ℂ 2 μ)) : IsProbabilityMeasure (born (U r.h.val)) :=
  born_probability _ ((U.norm_map _).trans r.h.property)

def base : Measure (ℕ → Ω) := Measure.infinitePi (fun _ : ℕ => born r.h.val)

instance base_probability : IsProbabilityMeasure r.base := by unfold base; infer_instance

theorem coordinate (i : ℕ) : MeasurePreserving (fun x => x i) r.base (born r.h.val) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => born r.h.val) i

def ratio (f : Lp ℂ 2 μ) (x : Ω) : ℂ := f x / r.h.val x

theorem ratio_measurable (f : Lp ℂ 2 μ) : Measurable (r.ratio f) :=
  (Lp.stronglyMeasurable f).measurable.div (Lp.stronglyMeasurable r.h.val).measurable

theorem vacuum_ac : born r.h.val ≪ μ := withDensity_absolutelyContinuous _ _

theorem ratio_vacuum : r.ratio r.h.val =ᵐ[born r.h.val] (fun _ => 1) := by
  filter_upwards [r.vacuum_ac.ae_le r.full] with x hx
  exact div_self hx

theorem ratio_inner (f g : Lp ℂ 2 μ) :
    (∫ x, ⟪r.ratio f x,r.ratio g x⟫_ℂ ∂born r.h.val) = ⟪f,g⟫_ℂ := by
  have hm : Measurable (fun x => ENNReal.ofReal (‖r.h.val x‖^2)) :=
    ((Lp.stronglyMeasurable r.h.val).measurable.norm.pow_const _).ennreal_ofReal
  rw [born,integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r.full] with x hx
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,
    ← Complex.mul_conj',RCLike.inner_apply,ratio,map_div₀]
  have hn : conj (r.h.val x) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hx
  field_simp

theorem ratio_density (f : Lp ℂ 2 μ) :
    (born r.h.val).withDensity (fun x => ENNReal.ofReal (‖r.ratio f x‖^2)) = born f := by
  unfold born
  rw [← withDensity_mul μ ((Lp.stronglyMeasurable r.h.val).measurable.norm.pow_const 2).ennreal_ofReal
    ((r.ratio_measurable f).norm.pow_const 2).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [r.full] with x hx
  have hn := norm_ne_zero_iff.mpr hx
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (sq_nonneg _),ratio,norm_div,div_pow]
  congr 1
  field_simp

theorem ratio_mass (f : Lp ℂ 2 μ) {s : Set Ω} (hs : MeasurableSet s) :
    (∫⁻ x in s, ENNReal.ofReal (‖r.ratio f x‖^2) ∂born r.h.val) = born f s := by
  rw [← withDensity_apply _ hs,r.ratio_density]

theorem coordinate_ae (i : ℕ) {p : Ω → Prop} (he : ∀ᵐ x ∂born r.h.val, p x) :
    ∀ᵐ x ∂r.base, p (x i) :=
  (r.coordinate i).quasiMeasurePreserving.ae he

theorem vacuum_all : ∀ᵐ x ∂r.base, ∀ i, r.ratio r.h.val (x i) = 1 :=
  ae_all_iff.mpr fun i => r.coordinate_ae i r.ratio_vacuum

#print axioms ratio_inner
#print axioms ratio_mass
#print axioms vacuum_all
end ADM.Gowdy.Position.Chart
