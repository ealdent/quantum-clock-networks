import SplitPathMatrix
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # The limiting form and its Hilbert completion

A finitely supported family assigns a Fock vector to each lapse. The Gram
form is the limit of actual cutoff Gram forms. Completing its seminorm
identifies all families at distance zero. -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- Finite sums of histories organized by their effective lapses. -/
abbrev Family := R →₀ Space

/-- Realize a family by single-step histories in the original Hilbert space. -/
def realize (j : ℕ) : Family →ₗ[ℂ] Space :=
  Finsupp.lsum ℂ (fun f : R => (pathOp [(f,1)] j).toLinearMap)

/-- The proposed limiting form, with all cross terms. -/
def form (u v : Family) : ℂ :=
  u.sum fun f x => v.sum fun g y => (Real.exp (-variance (g-f) / 2) : ℂ) * ⟪x,y⟫_ℂ

theorem form_limit (u v : Family) :
    Tendsto (fun j => ⟪realize j u,realize j v⟫_ℂ) atTop (𝓝 (form u v)) := by
  simp only [realize,form,Finsupp.lsum_apply,Finsupp.sum,
    ContinuousLinearMap.coe_coe,sum_inner]
  simp only [inner_sum]
  apply tendsto_finset_sum
  intro f _
  apply tendsto_finset_sum
  intro g _
  simpa only [effective,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,one_smul] using path_overlap [(f,1)] [(g,1)] (u f) (v g)

theorem form_single (f g : R) (x y : Space) :
    form (Finsupp.single f x) (Finsupp.single g y) =
      (Real.exp (-variance (g-f) / 2) : ℂ) * ⟪x,y⟫_ℂ := by
  simp [form]

theorem form_pos (u : Family) : 0 ≤ (form u u).re := by
  apply ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (form_limit u u))
  exact fun j => inner_self_nonneg (𝕜:=ℂ) (x:=realize j u)

private def limitingCore : PreInnerProductSpace.Core ℂ Family where
  inner := form
  conj_inner_symm u v := by
    apply tendsto_nhds_unique _ (form_limit u v)
    simpa only [Function.comp_def,inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp (form_limit v u)
  re_inner_nonneg := form_pos
  add_left u v w := by
    apply tendsto_nhds_unique (form_limit (u+v) w)
    simpa only [map_add,inner_add_left] using (form_limit u w).add (form_limit v w)
  smul_left u v c := by
    apply tendsto_nhds_unique (form_limit (c • u) v)
    simpa only [map_smul,inner_smul_left] using
      (tendsto_const_nhds (x:=conj c)).mul (form_limit u v)

/-- Give only this copy of the algebraic space the limiting seminorm. -/
def Carrier := Family

instance carrierGroup : AddCommGroup Carrier := inferInstanceAs (AddCommGroup Family)
instance carrierModule : Module ℂ Carrier := inferInstanceAs (Module ℂ Family)

private def core : PreInnerProductSpace.Core ℂ Carrier := limitingCore

instance carrierSeminorm : SeminormedAddCommGroup Carrier :=
  letI := core
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance carrierInner : InnerProductSpace ℂ Carrier :=
  letI := core
  letI : NormedSpace ℂ Carrier := InnerProductSpace.Core.toNormedSpace
  { core with
    norm_sq_eq_re_inner := fun x => by
      change Real.sqrt (form x x).re ^ 2 = (form x x).re
      exact Real.sq_sqrt (form_pos x) }

/-- The separated completion of the limiting seminormed space. -/
abbrev K := Completion Carrier

def into : Carrier →ₗᵢ[ℂ] K := Completion.toComplₗᵢ

def pack : Family →ₗ[ℂ] K :=
  into.toLinearMap.comp (LinearEquiv.refl ℂ Family).toLinearMap

theorem into_dense : DenseRange into := Completion.denseRange_coe

theorem pack_dense : DenseRange pack := by
  intro z
  refine closure_mono ?_ (into_dense z)
  rintro _ ⟨u,rfl⟩
  exact ⟨u,rfl⟩

theorem inner_pack (u v : Family) : ⟪pack u,pack v⟫_ℂ = form u v :=
  into.inner_map_map u v

theorem pack_limit (u v : Family) :
    Tendsto (fun j => ⟪realize j u,realize j v⟫_ℂ) atTop (𝓝 ⟪pack u,pack v⟫_ℂ) := by
  rw [inner_pack]
  exact form_limit u v

#print axioms Family
#print axioms realize
#print axioms form
#print axioms form_limit
#print axioms form_single
#print axioms form_pos
#print axioms Carrier
#print axioms carrierGroup
#print axioms carrierModule
#print axioms carrierSeminorm
#print axioms carrierInner
#print axioms K
#print axioms into
#print axioms pack
#print axioms into_dense
#print axioms pack_dense
#print axioms inner_pack
#print axioms pack_limit
end ADM.Split.Finite.GNS
