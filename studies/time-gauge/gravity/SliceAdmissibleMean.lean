import SliceAdmissibleTensor

/-! # Jointly continuous periodic fields give a continuous shape meter -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Lorentz Torus
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {t : ℝ}
  (H : SmoothFamily F) (hp : Periodic F spatial) (hc : ∀ x, jet (horizontal t) x ∈ Multi.common F)
open TorusSpace Quantum.TorusAtlas.Homogeneous

theorem mean_continuous (f : Ω → R)
    (hf : Continuous (fun p : Ω × X => eval p.2 (f p.1))) :
    Continuous (fun ξ => avg (f ξ)) := by
  let L := 2 * Real.pi
  let x : ((Ω × ℝ) × ℝ) × ℝ → Ω × X :=
    fun p => (p.1.1.1, ![p.1.1.2,p.1.2,p.2])
  have hx : Continuous x := by
    apply Continuous.prodMk (continuous_fst.comp (continuous_fst.comp continuous_fst))
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  let g : (Ω × ℝ) × ℝ → ℝ → ℝ :=
    fun p c => eval ![p.1.2,p.2,c] (f p.1.1)
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=g) (μ:=MeasureTheory.volume) (hf.comp hx) 0 L
  let g₂ : Ω × ℝ → ℝ → ℝ := fun p b => ∫ c in (0:ℝ)..L, g (p,b) c
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=g₂) (μ:=MeasureTheory.volume) h₁ 0 L
  let g₃ : Ω → ℝ → ℝ := fun ξ a => ∫ b in (0:ℝ)..L, g₂ (ξ,a) b
  have h₃ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=g₃) (μ:=MeasureTheory.volume) h₂ 0 L
  simp only [avg_apply]
  exact h₃.div_const _

theorem shape_continuous (j : Fin 5) :
    Continuous (fun ξ => Quantum.TorusAtlas.Homogeneous.reading j (spatialTensor H hp hc ξ)) := by
  exact (mean_continuous (fun ξ => pair (Quantum.TorusModuli.basis j) (spatialTensor H hp hc ξ))
    (tensor_pair H hp hc (Quantum.TorusModuli.basis j))).div
    ((mean_continuous (fun ξ => pair ADM.delta (spatialTensor H hp hc ξ)) (tensor_pair H hp hc ADM.delta)).div_const 3)
    (fun ξ => (tensor_trace H hp hc ξ).ne')

def scaled (a : ℝ) (j : Fin 5) : C(Ω,ℝ) :=
  ⟨fun ξ => a⁻¹ * Quantum.TorusAtlas.Homogeneous.reading j (spatialTensor H hp hc ξ),
    continuous_const.mul (shape_continuous H hp hc j)⟩
#print axioms mean_continuous
#print axioms shape_continuous

end LocalAction

end ADM.Slice
