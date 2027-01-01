import TorusAtlasCutoff

/-! # Derivatives of the pullbacks under the finite-section projections

A varying input map L and a varying evaluation point x enter as a single
parameter. Differentiation in the second variable keeps the full operator
topology at every order. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {L : E →L[ℝ] E} {x : E}

abbrev Space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] E) × E

theorem apply_smooth (hf : AnalyticAt ℝ f (L x)) :
    ContDiffAt ℝ ω (fun z : Space E => f (z.1 z.2)) (L,x) :=
  hf.contDiffAt.comp (L,x) (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem derivative_smooth (hf : AnalyticAt ℝ f (L x)) (n : ℕ) :
    ContDiffAt ℝ ω (fun z : Space E => iteratedFDeriv ℝ n (f ∘ z.1) z.2) (L,x) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp (L,x) (apply_smooth hf)
  | succ n ih =>
    have h : ContDiffAt ℝ ω (fun z : Space E × E => (z.1.1,z.2)) ((L,x),x) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have e := ContDiffAt.fderiv (g:=Prod.snd) (f:=fun z : Space E => iteratedFDeriv ℝ n (f ∘ z.1))
      (ih.comp ((L,x),x) h) (contDiffAt_snd (n:=ω)) (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp (L,x) e

theorem first_smooth (hf : AnalyticAt ℝ f (L x)) :
    ContDiffAt ℝ ω (fun z : Space E => fderiv ℝ (f ∘ z.1) z.2) (L,x) := by
  have h : ContDiffAt ℝ ω (fun z : Space E × E => (z.1.1,z.2)) ((L,x),x) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have q := (apply_smooth hf).comp ((L,x),x) h
  exact ContDiffAt.fderiv (g:=Prod.snd) (f:=fun z : Space E => (f ∘ z.1))
    q contDiffAt_snd (by simp)

#print axioms derivative_smooth
#print axioms first_smooth
end ADM.Quantum.TorusAtlas
