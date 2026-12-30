import TorusPacketFixedRate

/-! # Exact finite Gaussian marginals of the unprojected infinite coherent state -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Fixed

theorem gaussian_integral {ι : Type} [Fintype ι] (g : (ι → ℂ) → ℝ) :
    (∫ y, g y ∂law ι) = ∫ y, g y * Real.exp (-(∑ i, ‖y i‖^2)) ∂area ι := by
  have he := law_integral (fun y : ι → ℂ => (g y : ℂ))
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_inj] at he
  rw [he,area_integral,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [joint,density,Finset.prod_div_distrib,← Real.exp_sum,Finset.sum_neg_distrib,
    Finset.prod_const,Finset.card_univ]
  rw [div_eq_mul_inv]
  ring

theorem finite_diagonal (x : Mode S → ℂ) (f : (Mode S → ℂ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    (⟪Ray.insert S (coherent x),operator (cylinder f) (cylinder_measurable hf)
      (cylinder_bound hb) (Ray.insert S (coherent x))⟫_ℂ).re =
      ∫ y, f (x - y) ∂law (Mode S) := by
  rw [Ray.insert_diagonal f hf hb,gaussian_integral,area_integral,area_integral]
  congr 1
  let g := fun y : Mode S → ℂ => f (x-y) * Real.exp (-(∑ i, ‖y i‖^2))
  refine Eq.trans ?_ (integral_sub_left_eq_self g volume x)
  apply integral_congr_ae
  filter_upwards with y
  simp only [g,sub_sub_cancel,Pi.sub_apply]

variable {T : Finset Site} {α : Labels}
variable (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C)
include hf hb

theorem nested_diagonal (α : Labels) (hst : S ⊆ T) :
    (⟪sectionVector α T,operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hb)
      (sectionVector α T)⟫_ℂ).re = ∫ y, f (α ∘ embed S - y) ∂law (Mode S) := by
  let e := TorusQuantum.modeIn hst
  let g : (Mode T → ℂ) → ℝ := fun y => f (y ∘ e)
  have hg : Measurable g := hf.comp (marginal e).measurable
  have hB : ∀ y, |g y| ≤ C := fun y => hb _
  have he (x : Labels) : (x ∘ embed T) ∘ e = x ∘ embed S := by
    funext i
    simp only [e,Function.comp_apply,embed_grow]
  have hfg : cylinder f = cylinder g := funext fun y => congrArg f (he y).symm
  have heq : operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hb) =
      operator (cylinder g) (cylinder_measurable hg) (cylinder_bound hB) := by
    congr 1
  have hme : Measurable (fun y : Mode S → ℂ => f (α ∘ embed S - y)) :=
    hf.comp (measurable_const.sub measurable_id)
  rw [heq,sectionVector,finite_diagonal _ g hg hB,← (marginal e).map_eq,
    integral_map (marginal e).measurable.aemeasurable
      hme.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  change f ((α ∘ embed T - y) ∘ e) = f (α ∘ embed S - y ∘ e)
  rw [← he α]
  rfl

theorem marginal_diagonal (ha : SquareSummable α) :
    (⟪vector α ha,operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hb)
      (vector α ha)⟫_ℂ).re = ∫ y, f (α ∘ embed S - y) ∂law (Mode S) := by
  let A := operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hb)
  have ht := (section_limit ha).inner (𝕜:=ℂ) ((A.continuous.tendsto _).comp (section_limit ha))
  apply tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop S] with T hst using (nested_diagonal f hf hb α hst).symm

theorem marginal_insert (ha : SquareSummable α) :
    (⟪vector α ha,operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hb)
      (vector α ha)⟫_ℂ).re =
    (⟪sectionVector α S,operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hb)
      (sectionVector α S)⟫_ℂ).re :=
  (marginal_diagonal f hf hb ha).trans (nested_diagonal f hf hb α Subset.rfl).symm

#print axioms marginal_diagonal
#print axioms marginal_insert

end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
