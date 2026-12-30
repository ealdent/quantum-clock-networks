import HalfClassification
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Realizing each admissible mixture

The ambient L² space has a Hilbert space of Gaussian polynomials in
each fibre. We take the closure of the actual range, so no assumption
of polynomial density for the chosen measure is needed.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Weight HalfFock HalfFock.Variance MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

def fibre (p : P) (t : ℝ≥0) : HalfFock.Space :=
  embed (rescale (Real.sqrt (t:ℝ)) p)

private theorem continuous_rescale (p q : P) :
    Continuous (fun a : ℝ => embed (rescale a p * q)) := by
  induction p using polys_induction generalizing q with
  | constant c =>
    simp only [rescale_lit]
    exact continuous_const
  | add p r hp hr =>
    simp only [map_add,add_mul]
    exact (hp q).add (hr q)
  | step f p ih =>
    have he (a : ℝ) : embed (rescale a (HalfFock.field f*p) * q) =
        (a:ℂ) • embed (rescale a p * (HalfFock.field f*q)) := by
      rw [map_mul (rescale a),rescale_field,smul_mul_assoc,smul_mul_assoc,map_smul,
        mul_comm (HalfFock.field f),mul_assoc]
    simp only [he]
    exact Complex.continuous_ofReal.smul (ih _)

theorem fibre_continuous (p : P) : Continuous (fibre p) := by
  have hc : Continuous (fun a : ℝ => embed (rescale a p)) := by
    simpa only [mul_one] using continuous_rescale p 1
  exact hc.comp (Real.continuous_sqrt.comp NNReal.continuous_coe)

variable {μ : Measure ℝ≥0} (h : Moments.HasMoments μ)

include h in
theorem norm_integrable (p : P) : Integrable (fun t => ‖fibre p t‖^2) μ := by
  refine (h.polynomial (poly (adj p*p))).re.congr (Filter.Eventually.of_forall fun t => ?_)
  change ((poly (adj p*p)).eval ((t:ℝ):ℂ)).re = ‖fibre p t‖^2
  rw [poly_sqrt _ (t := (t:ℝ)) t.property,moment_sq,Complex.ofReal_re]
  rfl

include h in
theorem fibre_mem (p : P) : MemLp (fibre p) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (fibre_continuous p).aestronglyMeasurable).mpr
    (norm_integrable h p)

def superpose : P →ₗ[ℂ] Lp HalfFock.Space 2 μ where
  toFun p := (fibre_mem h p).toLp _
  map_add' p q := by
    apply Lp.ext
    refine (fibre_mem h (p+q)).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(fibre_mem h p).coeFn_toLp,(fibre_mem h q).coeFn_toLp] with x hp hq
    rw [Pi.add_apply,hp,hq,fibre,fibre,fibre,map_add,map_add]
  map_smul' c p := by
    apply Lp.ext
    refine (fibre_mem h (c • p)).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(fibre_mem h p).coeFn_toLp] with x hp
    rw [Pi.smul_apply,hp,fibre,fibre,map_smul,map_smul]
    rfl

theorem superpose_ae (p : P) : ⇑(superpose h p) =ᵐ[μ] fibre p :=
  (fibre_mem h p).coeFn_toLp

theorem superpose_inner (p q : P) :
    ⟪superpose h p,superpose h q⟫_ℂ = ∫ t : ℝ≥0, gaussian t p q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [superpose_ae h p,superpose_ae h q] with t hp hq
  rw [hp,hq]
  rfl

def sector : Submodule ℂ (Lp HalfFock.Space 2 μ) :=
  (LinearMap.range (superpose h)).topologicalClosure

instance sector_complete : CompleteSpace (sector h) :=
  (LinearMap.range (superpose h)).isClosed_topologicalClosure.isComplete.completeSpace_coe

def includeSector : P →ₗ[ℂ] sector h :=
  (superpose h).codRestrict (sector h) (fun p =>
    (LinearMap.range (superpose h)).le_topologicalClosure ⟨p,rfl⟩)

theorem includeSector_dense : DenseRange (includeSector h) := by
  rw [DenseRange,Subtype.dense_iff]
  intro x hx
  have hs : Set.range (superpose h) ⊆
      Subtype.val '' Set.range (includeSector h) := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨p,rfl⟩,rfl⟩
  exact closure_mono hs hx

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

def realize : Tests u Λ →ₗ[ℂ] sector h := (includeSector h).comp (reduce s)

theorem realize_ae (p : Tests u Λ) :
    ⇑(realize h s p).val =ᵐ[μ] fibre (reduce s p) :=
  superpose_ae h _

theorem realize_dense : DenseRange (realize h s) := by
  intro x
  refine closure_mono ?_ (includeSector_dense h x)
  rintro _ ⟨p,rfl⟩
  exact ⟨sectionMap _ p,by rw [realize,LinearMap.comp_apply,reduce_section]⟩

theorem realize_represents : Represents s (realize h s) μ :=
  fun p q => superpose_inner h (reduce s p) (reduce s q)

theorem realize_properties [IsProbabilityMeasure μ] :
    DenseRange (realize h s) ∧ SpatialSym s (realize h s) ∧ NormalSym s (realize h s) ∧
      ‖realize h s (start _)‖ = 1 :=
  ⟨realize_dense h s,(classification s _).mpr ⟨μ,h,inferInstance,realize_represents h s⟩⟩

#print axioms norm_integrable
#print axioms superpose_inner
#print axioms sector_complete
#print axioms realize_ae
#print axioms realize_represents
#print axioms realize_properties
end ADM.Quantum.Half.Classification
