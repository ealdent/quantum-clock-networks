import GowdyArealReductionChart

/-! # All positive orbit areas give equivalent constrained canonical data -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

open Set
variable {x y : Chart} {ψ η : Field} {S T : ℝ}

theorem identify (h : Realizes ε L R x φ γ) (k : Realizes ε L R y ψ η)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hf : EqOn φ ψ halfPlane)
    (hg : EqOn γ η halfPlane) : x = y := by
  have ht := div_pos hR hL
  have he := h.dev.trace.eq k.dev.trace ht hf
  have hd : x.data = y.data := by
    rw [← (invert hε hL hR x.data).2,he,(invert hε hL hR _).2]
  have hp : x.piL = y.piL := by
    rw [← h.pi,← k.pi,he]
    unfold logMomentum
    simp_rw [fun z : ℝ => hg (show (R/L,z) ∈ halfPlane from ht)]
  have hl := h.ell.trans k.ell.symm
  cases x
  cases y
  simp only [Chart.mk.injEq]
  exact ⟨hl,hp,hd⟩

theorem retime (h : Realizes ε L R x φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hS : 0 < S) :
    ∃ y, Realizes ε L S y φ γ := by
  have ht := div_pos hS hL
  have hd : Development (snapshot h.dev.field ht) (S/L) (γ (S/L,0)) φ γ :=
    ⟨h.dev.field,h.dev.potential,h.dev.vacuum,h.dev.torus,snapshot_trace _ _,rfl⟩
  exact ⟨_,chart_of_trace hd hε hL hS⟩

/-- The scale is positive already at the level of the coordinates. -/
abbrev Phase := {x : Chart // Shell x}

theorem realized (x : Phase) (hε : ε^2 = 1) (hR : 0 < R) :
    ∃ φ γ, Realizes ε (exp x.val.ell) R x.val φ γ :=
  (exists_realization hε (exp_pos _) hR _).mpr ⟨(log_exp _).symm,x.property⟩

theorem evolve_exists (x : Phase) (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) :
    ∃ y : Phase, ∀ φ γ, Realizes ε (exp x.val.ell) R x.val φ γ →
      Realizes ε (exp x.val.ell) S y.val φ γ := by
  obtain ⟨φ,γ,h⟩ := realized x hε hR
  obtain ⟨y,k⟩ := retime h hε (exp_pos _) hS
  refine ⟨⟨y,admissible k hε (exp_pos _) hS⟩,?_⟩
  intro ψ η h'
  obtain ⟨a,ha⟩ := retime h' hε (exp_pos _) hS
  obtain ⟨e,f⟩ := unique_realization h h' hε (exp_pos _) hR
  have he := identify k ha hε (exp_pos _) hS e f
  change Realizes _ _ _ y _ _
  rw [he]; exact ha

def flow (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) (x : Phase) :=
  (evolve_exists x hε hR hS).choose

theorem runs (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) (x : Phase)
    (h : Realizes ε (exp x.val.ell) R x.val φ γ) :
    Realizes ε (exp x.val.ell) S (flow hε hR hS x).val φ γ :=
  (evolve_exists x hε hR hS).choose_spec φ γ h

theorem fixed_scale (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) (x : Phase) :
    (flow hε hR hS x).val.ell = x.val.ell := by
  obtain ⟨φ,γ,h⟩ := realized x hε hR
  exact (runs hε hR hS x h).ell.trans (log_exp _)

theorem flow_self (hε : ε^2 = 1) (hR : 0 < R) (x : Phase) :
    flow hε hR hR x = x := by
  obtain ⟨φ,γ,h⟩ := realized x hε hR
  exact Subtype.ext (identify (runs hε hR hR x h) h hε (exp_pos _) hR
    (fun _ _ => rfl) (fun _ _ => rfl))

theorem flow_comp (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) (hT : 0 < T) (x : Phase) :
    flow hε hS hT (flow hε hR hS x) = flow hε hR hT x := by
  obtain ⟨φ,γ,h⟩ := realized x hε hR
  have k := runs hε hR hS x h
  have hh := runs (φ:=φ) (γ:=γ) hε hS hT (flow hε hR hS x)
  rw [fixed_scale] at hh
  exact Subtype.ext (identify (hh k) (runs hε hR hT x h) hε (exp_pos _) hT
    (fun _ _ => rfl) (fun _ _ => rfl))

def equivalence (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) : Phase ≃ Phase where
  toFun := flow hε hR hS
  invFun := flow hε hS hR
  left_inv x := (flow_comp hε hR hS hR x).trans (flow_self hε hR x)
  right_inv x := (flow_comp hε hS hR hS x).trans (flow_self hε hS x)

#print axioms identify
#print axioms retime
#print axioms realized
#print axioms evolve_exists
#print axioms runs
#print axioms fixed_scale
#print axioms flow_self
#print axioms flow_comp
#print axioms equivalence

end ADM.Gowdy.ArealReduction
