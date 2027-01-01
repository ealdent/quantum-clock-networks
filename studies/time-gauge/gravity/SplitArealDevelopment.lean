import SplitArealVelocity
import GowdyFlowSmooth

/-! # A smooth vacuum development from the polarized data -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

/-- A normalized development in the marked torus coordinates. -/
abbrev Evolved (p t : ℝ) (a : R) (φ γ : Field) : Prop :=
  Gowdy.AxialTrace.Development (start p t) ((profile_smooth p a).of_le (by simp)) φ γ

theorem develop (hp : p ≠ 0) (ht : t ≠ 0) (a : R) : ∃ φ γ, Evolved p t a φ γ :=
  ⟨_,_,Gowdy.AxialTrace.develop (start_pos hp ht) ((profile_smooth p a).of_le (by simp))
    (profile_periodic p a)⟩

theorem unique (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) (k : Evolved p t a ψ η) :
    Set.EqOn φ ψ halfPlane ∧ Set.EqOn γ η halfPlane :=
  Gowdy.AxialTrace.unique (start_pos hp ht) h k

theorem smooth (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) :
    ContDiffOn ℝ ∞ φ halfPlane ∧ ContDiffOn ℝ ∞ γ halfPlane :=
  Gowdy.Cauchy.Development.smooth h (start_pos hp ht) contDiff_const (profile_smooth p a)

abbrev space (p t : ℝ) := Gowdy.AxialScale.metric (scale p t)
abbrev dual (p t : ℝ) := Gowdy.AxialScale.inverse (scale p t)
abbrev area (p t : ℝ) := Gowdy.AxialScale.area (scale p t)
abbrev connection (p t : ℝ) (φ γ : Field) :=
  Gowdy.levi (space p t φ γ) (dual p t φ γ)

theorem smooth_metric (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) (i j : Gowdy.Four) :
    ContDiffOn ℝ ∞ (space p t φ γ i j) halfPlane ∧
    ContDiffOn ℝ ∞ (dual p t φ γ i j) halfPlane := by
  obtain ⟨he,hg⟩ := smooth hp ht h
  constructor
  · intro z hz
    have hh := Gowdy.halfPlane_open.mem_nhds hz
    exact (Gowdy.AxialScale.metric_smooth _ (he.contDiffAt hh)
      (hg.contDiffAt hh) i j).contDiffWithinAt
  · intro z hz
    have hh := Gowdy.halfPlane_open.mem_nhds hz
    exact (Gowdy.AxialScale.inverse_smooth _ (he.contDiffAt hh)
      (hg.contDiffAt hh) hz i j).contDiffWithinAt

theorem vacuum (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) :
    ∀ z ∈ halfPlane, ∀ i j, Gowdy.ricci (connection p t φ γ) i j z = 0 :=
  Gowdy.AxialScale.vacuum (scale_pos hp ht) h.vacuum

theorem curved (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (hv : ∃ x y, eval x a ≠ eval y a) (h : Evolved p t a φ γ) :
    ∀ T : ℝ, 0 < T → ∃ x : ℝ,
      Gowdy.riemann (connection p t φ γ) 2 3 2 3 (T,x) ≠ 0 ∨
      Gowdy.riemann (connection p t φ γ) 3 1 3 1 (T,x) ≠ 0 := by
  obtain ⟨x,y,hv'⟩ := profile_ne hp ha hv
  exact Gowdy.AxialScale.curvedSlices (scale_pos hp ht)
    (Gowdy.AxialTrace.curved (start_pos hp ht) h hv')

#print axioms develop
#print axioms unique
#print axioms smooth
#print axioms smooth_metric
#print axioms vacuum
#print axioms curved

end ADM.Split.Areal
