import GowdyMeasureRatio

/-! # Finite products of one-coordinate ratios in the product vacuum law -/
noncomputable section
namespace ADM.Gowdy.Position.Chart
open MeasureTheory ProbabilityTheory Set Filter Product
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1450000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (r : Chart μ)

theorem factor_mass (s : Finset ℕ) (F : ℕ → Ω → ℝ≥0∞) (hm : ∀ i, Measurable (F i)) :
    (∫⁻ x, ∏ i ∈ s, F i (x i) ∂r.base) = ∏ i ∈ s, ∫⁻ y, F i y ∂born r.h.val := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → Ω) => F i (x i)) r.base :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => born r.h.val) (X := F) hm
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind (fun i => (hm i).comp (measurable_pi_apply _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← (r.coordinate i).map_eq]
  exact (lintegral_map (hm i) (measurable_pi_apply i)).symm

theorem factor_inner (s : Finset ℕ) (F : ℕ → Ω → ℂ) (hm : ∀ i, Measurable (F i)) :
    (∫ x, ∏ i ∈ s, F i (x i) ∂r.base) = ∏ i ∈ s, ∫ y, F i y ∂born r.h.val := by
  let a := fun x : s → Ω => ∏ i : s, F i.val (x i)
  have ha : Measurable a := Finset.measurable_fun_prod _ fun i _ =>
    (hm i.val).comp (measurable_pi_apply i)
  have he (x : ℕ → Ω) : (∏ i ∈ s, F i (x i)) = a (s.restrict x) := by
    exact (Finset.prod_attach s (fun i => F i (x i))).symm
  simp_rw [he]
  rw [base,integral_restrict_infinitePi (fun _ : ℕ => born r.h.val) ha.aestronglyMeasurable]
  unfold a
  rw [integral_fintype_prod_eq_prod (fun i : s => F i.val)]
  exact Finset.prod_attach s (fun i => ∫ y, F i y ∂born r.h.val)

def packet (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) (x : ℕ → Ω) : ℂ := ∏ i ∈ s, r.ratio (f i) (x i)

theorem packet_measurable (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) : Measurable (r.packet s f) :=
  Finset.measurable_fun_prod _ fun i _ => (r.ratio_measurable _).comp (measurable_pi_apply i)

theorem packet_density (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) (x : ℕ → Ω) :
    ENNReal.ofReal (‖r.packet s f x‖^2) = ∏ i ∈ s, ENNReal.ofReal (‖r.ratio (f i) (x i)‖^2) := by
  rw [packet,norm_prod,← Finset.prod_pow,ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]

theorem packet_mass (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖r.packet s f x‖^2) ∂r.base) =
    ∏ i ∈ s, ENNReal.ofReal (‖f i‖^2) := by
  simp_rw [r.packet_density]
  rw [r.factor_mass s (fun i y => ENNReal.ofReal (‖r.ratio (f i) y‖^2))
    (fun i => ((r.ratio_measurable _).norm.pow_const 2).ennreal_ofReal)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← born_univ,← r.ratio_mass _ MeasurableSet.univ,Measure.restrict_univ]

theorem packet_mem (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) : MemLp (r.packet s f) 2 r.base := by
  have hm := r.packet_measurable s f
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,
    ← lintegral_ofReal_ne_top_iff_integrable (hm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _),r.packet_mass]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem packet_inner (s : Finset ℕ) (f g : ℕ → Lp ℂ 2 μ) :
    (∫ x, ⟪r.packet s f x,r.packet s g x⟫_ℂ ∂r.base) = ∏ i ∈ s, ⟪f i,g i⟫_ℂ := by
  have hm (i : ℕ) : Measurable (fun y => ⟪r.ratio (f i) y,r.ratio (g i) y⟫_ℂ) :=
    by
      simp only [RCLike.inner_apply]
      exact (r.ratio_measurable (g i)).mul (Complex.continuous_conj.measurable.comp
        (r.ratio_measurable (f i)))
  have he (x : ℕ → Ω) : ⟪r.packet s f x,r.packet s g x⟫_ℂ =
      ∏ i ∈ s, ⟪r.ratio (f i) (x i),r.ratio (g i) (x i)⟫_ℂ := by
    simp only [packet,RCLike.inner_apply,map_prod,Finset.prod_mul_distrib]
  simp_rw [he]
  rw [r.factor_inner s _ hm]
  simp_rw [r.ratio_inner]

#print axioms packet_mass
#print axioms packet_mem
#print axioms packet_inner
end ADM.Gowdy.Position.Chart
