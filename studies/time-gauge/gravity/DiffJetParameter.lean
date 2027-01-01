import DiffJetCanonical
import Mathlib.Analysis.Analytic.CPolynomial

/-! # Finite tables of derivative tensors and smooth parameter dependence -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {s : S}
  {k n : ℕ} {r : WithTop ℕ∞} {x : E}

/-- Entries are arbitrary multilinear maps, with no symmetry constraints. -/
abbrev Table (k : ℕ) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ i : Fin (k+1), E [×i.val]→L[ℝ] F

def jets (k : ℕ) (f : E → F) (x : E) : Table k E F := fun i => iteratedFDeriv ℝ i f x

def synth (A : Table k E F) (x z : E) : F :=
  ∑ i, (i.val.factorial : ℝ)⁻¹ • A i (fun _ => z - x)

theorem synth_jets (k : ℕ) (f : E → F) (x : E) : synth (jets k f x) x = cut k f x := by
  funext z
  rw [cut_apply,← Fin.sum_univ_eq_sum_range]
  rfl

theorem smooth_apply {A : S → E [×n]→L[ℝ] F} {z : S → Fin n → E}
    (hA : ContDiffAt ℝ r A s) (hz : ContDiffAt ℝ r z s) :
    ContDiffAt ℝ r (fun t => A t (z t)) s :=
  (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] F)).cpolynomialAt_uncurry_of_multilinear.contDiffAt.comp s
    (hA.prodMk hz)

theorem smooth_synth {A : S → Table k E F} {p z : S → E}
    (hA : ContDiffAt ℝ r A s) (hp : ContDiffAt ℝ r p s) (hz : ContDiffAt ℝ r z s) :
    ContDiffAt ℝ r (fun t => synth (A t) (p t) (z t)) s := by
  unfold synth
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.smul
    (smooth_apply (contDiffAt_pi.mp hA i) (contDiffAt_pi.mpr fun _ => hz.sub hp))

theorem smooth_jets {f : E → F} (hf : ContDiffAt ℝ (r + k) f x) :
    ContDiffAt ℝ r (jets k f) x := by
  apply contDiffAt_pi.mpr
  intro i
  exact hf.iteratedFDeriv_right (add_le_add le_rfl (by exact_mod_cast Nat.le_of_lt_succ i.isLt))

/-- Differentiating just the second argument of a jointly analytic function. -/
theorem smooth_partial {f : S → E → F}
    (hf : ContDiffAt ℝ ω (Function.uncurry f) (s,x)) (n : ℕ) :
    ContDiffAt ℝ ω (fun t : S × E => iteratedFDeriv ℝ n (f t.1) t.2) (s,x) := by
  induction n with
  | zero =>
    exact hf.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ E F).symm : _ →L[ℝ] E [×0]→L[ℝ] F)
  | succ n ih =>
    have hu : ContDiffAt ℝ ω
        (Function.uncurry (fun t : S × E => iteratedFDeriv ℝ n (f t.1))) ((s,x),x) :=
      ih.comp ((s,x),x) (f := fun p : (S × E) × E => (p.1.1,p.2))
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ ω
        (fun t : S × E => fderiv ℝ (iteratedFDeriv ℝ n (f t.1)) t.2) (s,x) :=
      hu.fderiv contDiffAt_snd le_rfl
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm :
        _ →L[ℝ] E [×(n+1)]→L[ℝ] F)

theorem smooth_family_jets {f : S → E → F} {p : S → E}
    (hf : ContDiffAt ℝ ω (Function.uncurry f) (s,p s)) (hp : ContDiffAt ℝ ω p s) (k : ℕ) :
    ContDiffAt ℝ ω (fun t => jets k (f t) (p t)) s := by
  apply contDiffAt_pi.mpr
  intro i
  exact (smooth_partial hf i).comp s (f := fun t => (t,p t)) (contDiffAt_id.prodMk hp)

#print axioms synth_jets
#print axioms smooth_synth
#print axioms smooth_jets
#print axioms smooth_partial
#print axioms smooth_family_jets
end ADM.DiffJet
