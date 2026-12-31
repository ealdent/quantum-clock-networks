import DiffJetParameter

/-! # Jointly analytic families of finite jet polynomials -/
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

/-- Joint analyticity at the chosen parameter, at all evaluation points. -/
def Family (s : S) (f : S → E → F) : Prop :=
  ∀ y : E, ContDiffAt ℝ ω (Function.uncurry f) (s,y)

variable {f : S → E → F} {g : S → F → G} {p : S → E}

theorem Family.synth {A : S → Table k E F} (hA : ContDiffAt ℝ ω A s)
    (hp : ContDiffAt ℝ ω p s) : Family s (fun t => DiffJet.synth (A t) (p t)) :=
  fun _ => smooth_synth hA.fst' hp.fst' contDiffAt_snd

theorem Family.comp (hg : Family s g) (hf : Family s f) :
    Family s (fun t => g t ∘ f t) :=
  fun y => (hg (f s y)).comp₂ (f₁ := Prod.fst) (f₂ := Function.uncurry f)
    contDiffAt_fst (hf y)

theorem Family.eval (hf : Family s f) (hp : ContDiffAt ℝ ω p s) :
    ContDiffAt ℝ ω (fun t => f t (p t)) s :=
  (hf (p s)).comp₂ (f₁ := id) contDiffAt_id hp

theorem Family.fixed (hf : Family s f) (y : E) : ContDiffAt ℝ ω (f s) y :=
  (hf y).comp₂ (f₁ := fun _ => s) (f₂ := id) contDiffAt_const contDiffAt_id

theorem Family.derivatives (hf : Family s f) (hp : ContDiffAt ℝ ω p s) (n : ℕ) :
    ContDiffAt ℝ ω (fun t => iteratedFDeriv ℝ n (f t) (p t)) s :=
  (smooth_partial (hf (p s)) n).comp₂ (f₁ := id) contDiffAt_id hp

theorem Family.linear (hf : Family s f) (hp : ContDiffAt ℝ ω p s) :
    ContDiffAt ℝ ω (fun t => fderiv ℝ (f t) (p t)) s :=
  (hf (p s)).fderiv hp le_rfl

theorem Family.cut (hf : Family s f) (hp : ContDiffAt ℝ ω p s) (k : ℕ) :
    Family s (fun t => DiffJet.cut k (f t) (p t)) := by
  simp_rw [← synth_jets]
  exact Family.synth (smooth_family_jets (hf (p s)) hp k) hp

theorem Family.approx {L : S → F →L[ℝ] E} (hf : Family s f)
    (hp : ContDiffAt ℝ ω p s) (hL : ContDiffAt ℝ ω L s) (n : ℕ) :
    Family s (fun t => DiffJet.approx (f t) (p t) (L t) n) := by
  induction n with
  | zero => exact fun _ => hp.fst'
  | succ n ih =>
    intro y
    exact (hL.fst'.clm_apply contDiffAt_snd).add
      ((ih y).sub (hL.fst'.clm_apply ((hf.comp ih) y)))

theorem Family.reverseJet [CompleteSpace E] (hf : Family s f) (hp : ContDiffAt ℝ ω p s)
    (hi : (fderiv ℝ (f s) (p s)).IsInvertible) (k : ℕ) :
    Family s (fun t => DiffJet.reverseJet k (f t) (p t)) :=
  (hf.cut hp k).approx hp
    (hi.contDiffAt_map_inverse.comp s (f := fun t => fderiv ℝ (f t) (p t)) (hf.linear hp)) k

theorem Family.localTerm [CompleteSpace E] (hf : Family s f) (hp : ContDiffAt ℝ ω p s)
    (hi : (fderiv ℝ (f s) (p s)).IsInvertible) (k n : ℕ) :
    ContDiffAt ℝ ω (fun t => DiffJet.localTerm k n (f t) (p t)) s :=
  (((hf.reverseJet hp hi k).cut (hf.eval hp) k).comp hf).derivatives hp n

theorem Family.displacement [CompleteSpace E] (hf : Family s f) (hg : Family s g)
    (hp : ContDiffAt ℝ ω p s) (hi : (fderiv ℝ (f s) (p s)).IsInvertible)
    (hj : (fderiv ℝ (g s) (f s (p s))).IsInvertible) (k n : ℕ) :
    ContDiffAt ℝ ω (fun t => DiffJet.displacement k n (f t) (g t) (p t)) s := by
  have hi' : (fderiv ℝ (g s ∘ f s) (p s)).IsInvertible := by
    rw [fderiv_comp _ ((hg.fixed _).differentiableAt (by exact le_top))
      ((hf.fixed _).differentiableAt (by exact le_top))]
    exact hj.comp hi
  have hu := (hf.reverseJet hp hi k).cut (hf.eval hp) k
  have hv := ((hg.comp hf).reverseJet hp hi' k).cut ((hg.comp hf).eval hp) k
  have hB := hg.cut (hf.eval hp) n
  have hA := hf.cut hp k
  exact (((hv.comp hB).comp hA).derivatives hp n).sub ((hu.comp hA).derivatives hp n)

#print axioms Family.cut
#print axioms Family.reverseJet
#print axioms Family.localTerm
#print axioms Family.displacement
end ADM.DiffJet
