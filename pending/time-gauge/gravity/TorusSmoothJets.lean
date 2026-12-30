import TorusAtlasProject
import TorusMetricRates
import TorusMetricJets

/-! # Recovering spatial derivatives from joint state/position Fréchet jets -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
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
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

abbrev JointSpace := State × Point

def directions : (js : List I) → Fin js.length → JointSpace
  | [] => Fin.elim0
  | j :: js => Fin.cons (0,axis j) (directions js)

def probeJet (js : List I) :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin js.length => JointSpace) ℝ (directions js)

def sample (f : State → R) (p : JointSpace) := eval p.2 (f p.1)

private theorem directional {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {γ : ℝ → E} {u : E} {f : E → G}
    (h : DifferentiableAt ℝ f (γ 0)) (hγ : HasDerivAt γ u 0) :
    HasDerivAt (f ∘ γ) (fderiv ℝ f (γ 0) u) 0 :=
  h.hasFDerivAt.comp_hasDerivAt 0 hγ

private theorem tested {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ : ℝ → G} {u : G} (l : G →L[ℝ] ℝ) (hγ : HasDerivAt γ u 0) :
    HasDerivAt (l ∘ γ) (l u) 0 := l.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ

private theorem takeJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {γ : ℝ → E} {u : E} {n : ℕ} (v : Fin n → E)
    (h : AnalyticAt ℝ g (γ 0)) (hγ : HasDerivAt γ u 0) :
    HasDerivAt (fun z => (iteratedFDeriv ℝ n g (γ z)) v)
      ((fderiv ℝ (iteratedFDeriv ℝ n g) (γ 0) u) v) 0 := by
  have m : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) (γ 0) :=
    (h.contDiffAt (n:=ω)).differentiableAt_iteratedFDeriv (by simp)
  exact tested (G:=ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ v)
      (directional (f:=iteratedFDeriv ℝ n g) (γ:=γ) m hγ)

theorem jet_identity {f : State → R} (js : List I) {x : Point}
    (h : AnalyticAt ℝ (sample f) (d,x)) :
    eval x (partials js (f d)) =
      probeJet js (iteratedFDeriv ℝ js.length (sample f) (d,x)) := by
  induction js generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply (f:=sample f) (𝕜:=ℝ) (x:=(d,x)) (directions [])).symm
  | cons j js ih =>
    let γ : ℝ → JointSpace := fun t => (d,x + t • axis j)
    have e : γ 0 = (d,x) := by simp [γ]
    have hγ : HasDerivAt γ (0,axis j) 0 := by
      simpa only [one_smul] using (hasDerivAt_const (0:ℝ) d).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x)
    have h0 : AnalyticAt ℝ (sample f) (γ 0) := e.symm ▸ h
    have dp := takeJet (γ:=γ) (directions js) h0 hγ
    have eq : (fun t : ℝ => eval (x + t • axis j) (partials js (f d))) =ᶠ[𝓝 0]
        (fun z => (iteratedFDeriv ℝ js.length (sample f) (γ z)) (directions js)) := by
      filter_upwards [hγ.continuousAt.eventually h0.eventually_analyticAt] with t ht
      exact ih ht
    have a := (hasDerivAt_axis j (partials js (f d)) x 0).unique
      (dp.congr_of_eventuallyEq eq)
    rw [zero_smul,add_zero,e] at a
    change eval x (chart.d j (partials js (f d))) =
      iteratedFDeriv ℝ (js.length+1) (sample f) (d,x)
        (Fin.cons (0,axis j) (directions js))
    rw [iteratedFDeriv_succ_apply_left,Fin.tail_cons,Fin.cons_zero]
    exact a

#print axioms jet_identity
end ADM.Quantum.TorusAtlas.Smooth
