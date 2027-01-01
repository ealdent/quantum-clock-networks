import DiffJetTables
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Straight variations of the diffeomorphism jet at the identity -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : E → E} {k m n : ℕ} {x : E}

/-- The actual affine variation in a lift of the identity chart. -/
def path (h : E → E) (t : ℝ) (z : E) := z + t • h z

theorem path_zero (h : E → E) : path h 0 = id := by
  funext z
  simp [path]

theorem path_smooth (hh : ContDiffAt ℝ n h x) (t : ℝ) : ContDiffAt ℝ n (path h t) x :=
  contDiffAt_id.add (contDiffAt_const.smul hh)

theorem path_derivative (hh : ContDiffAt ℝ n h x) (t : ℝ) :
    iteratedFDeriv ℝ n (path h t) x = iteratedFDeriv ℝ n id x + t • iteratedFDeriv ℝ n h x := by
  have hc : ContDiffAt ℝ n (fun z => t • h z) x := contDiffAt_const.smul hh
  exact (iteratedFDeriv_add_apply' contDiffAt_id hc).trans
    (congrArg (iteratedFDeriv ℝ n id x + ·) (iteratedFDeriv_const_smul_apply' hh))

theorem path_analytic (hh : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ ω (fun t => iteratedFDeriv ℝ n (path h t) x) 0 := by
  simp_rw [path_derivative hh]
  exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

theorem path_jets (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ ω (fun t => jets k (path h t) x) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  exact path_analytic (hh.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt))

theorem id_higher (hn : 1 < n) (x : E) :
    iteratedFDeriv ℝ n id x = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hc : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext z; exact fderiv_id
    ext v
    rw [iteratedFDeriv_succ_apply_right,hc,iteratedFDeriv_const_of_ne (show m ≠ 0 by omega)]
    rfl

theorem id_invertible (x : E) : (fderiv ℝ (id : E → E) x).IsInvertible := by
  rw [fderiv_id]
  exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩

theorem path_cut (hh : ContDiffAt ℝ k h x) :
    Family 0 (fun t => cut k (path h t) x) := by
  simp_rw [← synth_jets]
  exact Family.synth (path_jets hh) contDiffAt_const

/-- The truncated inverse as a polynomial in the absolute evaluation point. -/
def outer (k : ℕ) (h : E → E) (x : E) (t : ℝ) :=
  cut k (reverseJet k (path h t) x) (path h t x)

theorem outer_initial (hk : 1 ≤ k) (h : E → E) (x : E) : Same k x (outer k h x 0) id := by
  have a : Inverts k x id id := ⟨contDiffAt_id,contDiffAt_id,.refl _ _ _,.refl _ _ _⟩
  unfold outer
  rw [path_zero,a.reverseJet_cut hk]
  exact cut_same contDiffAt_id

theorem outer_analytic [CompleteSpace E] (hh : ContDiffAt ℝ k h x) (hk : 1 ≤ k) :
    Family 0 (outer k h x) := by
  have hi : (fderiv ℝ (cut k (path h 0) x) x).IsInvertible := by
    rw [(cut_same (path_smooth hh 0)).first hk,path_zero]; exact id_invertible _
  have hp : ContDiffAt ℝ ω (fun t => path h t x) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have a := ((path_cut hh).reverseJet (p := fun _ => x) contDiffAt_const hi k).cut hp k
  have e (t : ℝ) : reverseJet k (cut k (path h t) x) x = reverseJet k (path h t) x := by
    have w := cut_same (path_smooth hh t)
    rw [reverseJet,reverseJet,w.cut_eq,w.first hk]
  simp_rw [e] at a
  exact a

#print axioms path_derivative
#print axioms id_higher
#print axioms outer_initial
#print axioms outer_analytic
end ADM.DiffJet
