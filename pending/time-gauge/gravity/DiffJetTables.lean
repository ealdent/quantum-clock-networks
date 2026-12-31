import DiffJetFamily

/-! # Analytic outer maps of finite jet tables -/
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

variable {f : E → F} {g : F → G}

def chartTable (k n : ℕ) (t : E × Table n E F) : E [×n]→L[ℝ] E :=
  localTerm k n (synth t.2 t.1) t.1

def shiftTable (k n : ℕ) (t : E × Table k E F × Table n F G) : E [×n]→L[ℝ] E :=
  let a := synth t.2.1 t.1
  displacement k n a (synth t.2.2 (a t.1)) t.1

theorem chart_factor (hf : ContDiffAt ℝ n f x) (hk : 1 ≤ k) (lo : k ≤ n) :
    localTerm k n f x = chartTable k n (x,jets n f x) := by
  unfold chartTable
  rw [synth_jets]
  exact localTerm_cut hf hk lo

theorem shift_factor (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ n g (f x))
    (hk : 1 ≤ k) (lo : k ≤ n) :
    displacement k n f g x = shiftTable k n (x,jets k f x,jets n g (f x)) := by
  simp only [shiftTable,synth_jets,(cut_same hf).value]
  exact displacement_cut hf hg hk lo

/-- This is analyticity in the ambient product of multilinear maps, with arbitrary
nearby table entries. The base table of the theorem comes from actual derivatives. -/
theorem analytic_chartTable [CompleteSpace E] (hf : ContDiffAt ℝ n f x)
    (hi : (fderiv ℝ f x).IsInvertible) (hn : 1 ≤ n) (k : ℕ) :
    ContDiffAt ℝ ω (@chartTable E F _ _ _ _ k n) (x,jets n f x) := by
  let t := (x,jets n f x)
  let a := fun p : E × Table n E F => synth p.2 p.1
  have ha : Family t a := Family.synth contDiffAt_snd contDiffAt_fst
  have i : (fderiv ℝ (a t) x).IsInvertible := by
    simp only [a,t,synth_jets,(cut_same hf).first hn]
    exact hi
  exact ha.localTerm (p := Prod.fst) contDiffAt_fst i k n

theorem analytic_shiftTable [CompleteSpace E] (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ n g (f x)) (hi : (fderiv ℝ f x).IsInvertible)
    (hj : (fderiv ℝ g (f x)).IsInvertible) (hk : 1 ≤ k) (lo : k ≤ n) :
    ContDiffAt ℝ ω (@shiftTable E F G _ _ _ _ _ _ k n) (x,jets k f x,jets n g (f x)) := by
  let t := (x,jets k f x,jets n g (f x))
  let a := fun p : E × Table k E F × Table n F G => synth p.2.1 p.1
  let b := fun p : E × Table k E F × Table n F G => synth p.2.2 (a p p.1)
  have ha : Family t a := Family.synth contDiffAt_snd.fst contDiffAt_fst
  have hb : Family t b := Family.synth contDiffAt_snd.snd (ha.eval contDiffAt_fst)
  have i : (fderiv ℝ (a t) x).IsInvertible := by
    simp only [a,t,synth_jets,(cut_same hf).first hk]
    exact hi
  have j : (fderiv ℝ (b t) (a t x)).IsInvertible := by
    simp only [b,a,t,synth_jets,(cut_same hf).value,(cut_same hg).first (hk.trans lo)]
    exact hj
  exact ha.displacement hb (p := Prod.fst) contDiffAt_fst i j k n

#print axioms chart_factor
#print axioms shift_factor
#print axioms analytic_chartTable
#print axioms analytic_shiftTable
end ADM.DiffJet
