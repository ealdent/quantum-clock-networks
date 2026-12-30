import ShapeMoving
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Ordinary joint smoothness and a pointwise derivative suffice for the
full spatial-jet condition that defines a geometric trajectory. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open scoped ContDiff
open Contact

private abbrev E := ℝ × Point
def joint (F : ℝ → R) (p : ℝ × Point) : ℝ := eval p.2 (F p.1)

private theorem diff_smooth {F : E → ℝ} (h : ContDiff ℝ ∞ F) (u : E) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ F p u) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

private theorem mixed {F : E → ℝ} (h : ContDiff ℝ ∞ F) (p a b : E) :
    fderiv ℝ (fun q => fderiv ℝ F q a) p b =
      fderiv ℝ (fun q => fderiv ℝ F q b) p a := by
  have hd := ((contDiff_infty_iff_fderiv.mp h).2.differentiable (by simp) p).hasFDerivAt
  rw [(hd.clm_apply (hasFDerivAt_const a p)).fderiv,
    (hd.clm_apply (hasFDerivAt_const b p)).fderiv]
  simpa using (h.contDiffAt (x:=p)).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) b a

private theorem joint_dt {F : E → ℝ} (h : ContDiff ℝ ∞ F) (s : ℝ) (x : Point) :
    HasDerivAt (fun t => F (t,x)) (fderiv ℝ F (s,x) (1,0)) s :=
  ((h.differentiable (by simp)) (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

private theorem joint_dx {F : E → ℝ} (h : ContDiff ℝ ∞ F) (s : ℝ) (x : Point) (i : I) :
    HasDerivAt (fun u : ℝ => F (s,x+u • axis i)) (fderiv ℝ F (s,x) (0,axis i)) 0 := by
  have hx : HasDerivAt (fun u : ℝ => x+u • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have hd := ((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const 0 s).prodMk hx)
  simpa only [Function.comp_def,zero_smul,add_zero] using hd

variable {F : ℝ → R} {f : R}

private theorem joint_d (h : ContDiff ℝ ∞ (joint F)) (i : I) :
    joint (fun s => chart.d i (F s)) = fun p => fderiv ℝ (joint F) p (0,axis i) := by
  funext p
  have d := (hasDerivAt_axis i (F p.1) p.2 0).unique (joint_dx h p.1 p.2 i)
  simpa only [zero_smul,add_zero] using d

private theorem criterion_d (h : ContDiff ℝ ∞ (joint F))
    (k : ∀ x, HasDerivAt (fun t => eval x (F t)) (eval x f) 0) (i : I) :
    ∀ x, HasDerivAt (fun t => eval x (chart.d i (F t))) (eval x (chart.d i f)) 0 := by
  intro x
  have e (y : Point) : eval y f = fderiv ℝ (joint F) (0,y) (1,0) :=
    (k y).unique (joint_dt h 0 y)
  have p := hasDerivAt_axis i f x 0
  simp only [zero_smul,add_zero,e] at p
  have q := p.unique (joint_dx (diff_smooth h (1,0)) 0 x i)
  rw [q,mixed h]
  have j := joint_dt (diff_smooth h (0,axis i)) 0 x
  change HasDerivAt (fun t => joint (fun s => chart.d i (F s)) (t,x)) _ _
  rw [joint_d h]
  exact j

private theorem secant_between (h : ContDiff ℝ ∞ (joint F))
    (k : ∀ x, HasDerivAt (fun t => eval x (F t)) (eval x f) 0) (y : E) :
    ∃ u : ℝ, |u| ≤ |y.1| ∧
      eval y.2 (secant F f y.1) = fderiv ℝ (joint F) (u,y.2) (1,0) := by
  by_cases ht : y.1 = 0
  · exact ⟨0,by rw [ht],by rw [ht,secant_zero]; exact (k y.2).unique (joint_dt h 0 y.2)⟩
  let g (s : ℝ) := eval y.2 (F (s*y.1))
  let d (s : ℝ) := fderiv ℝ (joint F) (s*y.1,y.2) (1,0) * y.1
  have hd (s : ℝ) : HasDerivAt g (d s) s := by
    simpa only [one_mul] using (joint_dt h (s*y.1) y.2).comp s
      ((hasDerivAt_id' s).mul_const y.1)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  refine ⟨u*y.1,?_,?_⟩
  · rw [abs_mul,abs_of_pos hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le
  simp only [g,d,one_mul,zero_mul,sub_zero,div_one] at he
  rw [secant_eval _ _ _ ht,div_eq_iff ht,he]

private theorem criterion_base (h : ContDiff ℝ ∞ (joint F))
    (k : ∀ x, HasDerivAt (fun t => eval x (F t)) (eval x f) 0) : Variation F f := by
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    ((diff_smooth h (1,0)).continuous.continuousAt (x:=(0,x))) ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  obtain ⟨u,hu,he⟩ := secant_between h k y
  rw [secant_zero,he,(k x).unique (joint_dt h 0 x)]
  apply hd
  refine lt_of_le_of_lt ?_ hy
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_le_max hu le_rfl

theorem smooth_jets (h : ContDiff ℝ ∞ (joint F))
    (k : ∀ x, HasDerivAt (fun t => eval x (F t)) (eval x f) 0) : JetVariation F f := by
  intro is
  induction is generalizing F f with
  | nil => exact criterion_base h k
  | cons i is ih =>
    have e (a : R) : partials (i::is) a = partials is (chart.d i a) := by
      clear ih
      induction is with
      | nil => rfl
      | cons j is ik =>
        change chart.d i (chart.d j (partials is a)) = chart.d j (partials is (chart.d i a))
        rw [chart.commute]
        exact congrArg (chart.d j) ik
    simp only [e]
    exact ih (by rw [joint_d h]; exact diff_smooth h _) (criterion_d h k i)

#print axioms smooth_jets
end ADM.Quantum.ShapeTime
