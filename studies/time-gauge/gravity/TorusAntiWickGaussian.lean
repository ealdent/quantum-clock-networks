import TorusAntiWickProjection
import Mathlib.Probability.Independence.InfinitePi

/-! # The normalized complex Gaussian reference law and all its marginals -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

def density (z : ℂ) : ℝ := Real.exp (-‖z‖^2) / π

theorem density_pos (z : ℂ) : 0 < density z := by unfold density; positivity

theorem density_integral : (∫ z, density z) = 1 := by
  have h : (∫ z : ℂ, Real.exp (-‖z‖^2)) = π := by simpa using plane_moment 0
  rw [show density = fun z : ℂ => Real.exp (-‖z‖^2) / π from rfl,
    integral_div,h,div_self Real.pi_ne_zero]

theorem density_integrable : Integrable density volume := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans density_integral)

def plane : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (density z))

theorem plane_apply (s : Set ℂ) : plane s = ENNReal.ofReal (∫ z in s, density z) := by
  rw [plane,withDensity_apply']
  exact (ofReal_integral_eq_lintegral_ofReal density_integrable.integrableOn
    (ae_of_all _ fun z => (density_pos z).le)).symm

instance : IsProbabilityMeasure plane where
  measure_univ := by rw [plane_apply,setIntegral_univ,density_integral,ENNReal.ofReal_one]

def law (κ : Type) : Measure (κ → ℂ) := Measure.infinitePi (fun _ : κ => plane)

instance (κ : Type) : IsProbabilityMeasure (law κ) := by unfold law; infer_instance

variable {ι κ : Type}

theorem coordinates_independent :
    iIndepFun (fun (i : κ) (z : κ → ℂ) => z i) (law κ) :=
  iIndepFun_infinitePi (μ:=fun _ : κ => plane) (X:=fun _ : κ => @id ℂ)
    (fun _ => measurable_id)

theorem coordinate (i : κ) : (law κ).map (fun z => z i) = plane :=
  (measurePreserving_eval_infinitePi (fun _ : κ => plane) i).map_eq

theorem marginal (e : ι ↪ κ) :
    MeasurePreserving (fun z : κ → ℂ => z ∘ e) (law κ) (law ι) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply (e i),?_⟩
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X:=fun i (z : κ → ℂ) => z (e i)) (fun _ => measurable_pi_apply _)).mp
    (coordinates_independent.precomp e.injective)
  simp only [coordinate] at h
  exact h

variable [Fintype ι]

def joint (z : ι → ℂ) := ∏ i, density (z i)

theorem joint_pos (z : ι → ℂ) : 0 < joint z :=
  Finset.prod_pos fun _ _ => density_pos _

theorem joint_integrable : Integrable (joint (ι:=ι)) volume := by
  have h : (∫ z : ι → ℂ, joint z) = 1 := by
    unfold joint
    rw [integral_fintype_prod_volume_eq_prod (fun _ : ι => density)]
    simp [density_integral]
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans h)

theorem law_finite (ι : Type) [Fintype ι] :
    law ι = volume.withDensity (fun z : ι → ℂ => ENNReal.ofReal (joint z)) := by
  rw [law,Measure.infinitePi_eq_pi]
  refine Measure.pi_eq fun s _ => ?_
  rw [withDensity_apply',← ofReal_integral_eq_lintegral_ofReal joint_integrable.integrableOn
    (ae_of_all _ fun z => (joint_pos z).le)]
  change ENNReal.ofReal (∫ z in univ.pi s, ∏ i, density (z i)
    ∂Measure.pi (fun _ : ι => volume)) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ : ι => density),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun z => (density_pos z).le))]
  simp only [plane_apply]

theorem law_integral (g : (ι → ℂ) → ℂ) :
    (∫ z, g z ∂law ι) = ∫ z, (joint z : ℂ) * g z := by
  have hm : Measurable (fun z : ι → ℂ => ENNReal.ofReal (joint z)) := by
    apply Measurable.ennreal_ofReal
    unfold joint density
    fun_prop
  rw [law_finite,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (joint_pos _).le,Complex.real_smul]

#print axioms marginal
#print axioms law_finite
#print axioms law_integral

end ADM.Quantum.AntiWick.Infinite
