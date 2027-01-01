import SliceWeylLineBase

/-! # Neutral occupation components and strong finite-support approximation -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- Each coordinate of a radiative vector is itself radiative. -/
def component (x : Space) (μ : Occ) : Space :=
  ⟨lp.single 2 μ (incl x μ), by
    intro ν hν
    by_cases h : ν = μ
    · subst ν; rw [lp.single_apply_self]; exact x.property μ hν
    · exact lp.single_apply_ne _ _ _ h⟩

theorem component_entry (x : Space) (μ ν : Occ) :
    incl (component x μ) ν = if ν = μ then incl x μ else 0 := by
  change lp.single (E:=fun _ : Occ => ℂ) 2 μ (incl x μ) ν = _
  by_cases h : ν = μ
  · subst ν; rw [lp.single_apply_self,if_pos rfl]
  · rw [lp.single_apply_ne _ _ _ h,if_neg h]

theorem component_sum (x : Space) : HasSum (component x) x := by
  unfold HasSum
  apply incl.isometry.isEmbedding.tendsto_nhds_iff.mpr
  simp only [Function.comp_def,map_sum]
  exact lp.hasSum_single (p:=2) (by norm_num) (incl x)

theorem component_flow (x : Space) (μ : Occ) (t : ℝ) :
    flow t (component x μ) = phase (-(total μ*t)) • component x μ := by
  apply incl.injective
  apply lp.ext
  funext ν
  rw [flow_apply,evolution_coeff,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    component_entry]
  split
  · subst ν; rfl
  · simp

theorem charged_zero {x : Space} (hx : toAmbient x ∈ neutral) {μ : Occ}
    (hm : charge μ ≠ 0) : component x μ = 0 := by
  obtain ⟨d,hd⟩ := Particles.flip_axis hm
  have h := congrArg (fun v => incl v μ) ((ambient_neutral_iff _).mp hx d)
  change incl (spatial d x) μ = incl x μ at h
  rw [spatial_apply,space_entry,hd] at h
  have h0 : incl x μ = 0 := by linear_combination (-1/2:ℂ) * h
  apply incl.injective
  apply lp.ext
  funext ν
  rw [component_entry,h0,ite_self,map_zero]
  rfl

#print axioms component_sum
#print axioms component_flow
#print axioms charged_zero
end ADM.Slice.Tidal.Fock.Line
