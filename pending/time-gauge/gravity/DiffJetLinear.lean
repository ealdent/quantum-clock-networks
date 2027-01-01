import DiffJetQuadratic

/-! # Fréchet derivative of the chart on admissible jet directions -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : E → E} {k m n : ℕ} {x : E}

theorem localTerm_id (x : E) (hk : 1 ≤ k) (hn : k < n) :
    localTerm k n id x = 0 := by
  have a : Inverts k x id id := ⟨contDiffAt_id,contDiffAt_id,.refl _ _ _,.refl _ _ _⟩
  rw [a.localTerm_eq hk]
  exact cut_higher id x hn

theorem jets_path (hh : ContDiffAt ℝ n h x) (t : ℝ) :
    jets n (path h t) x = jets n id x + t • jets n h x := by
  funext i
  exact path_derivative (hh.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)) t

theorem path_chain (hh : ContDiffAt ℝ n h x) (k : ℕ) (t : ℝ) :
    localTerm k n (path h t) x - iteratedFDeriv ℝ n (path h t) x =
    ∑ c : OrderedFinpartition n, (term x (outer k h x t) (path h t) c - term x id (path h t) c) := by
  have h₀ : ContDiffAt ℝ n (outer k h x t) (path h t x) := (cut_smooth _ _ _).contDiffAt
  have a := chain h₀ (path_smooth hh t) le_rfl
  have b := chain contDiffAt_id (path_smooth hh t) le_rfl
  rw [sum_sub_distrib]
  exact congrArg₂ (· - ·) a b

variable [CompleteSpace E]

/-- The full n-linear response at identity, with only finite smoothness on h. -/
theorem localTerm_rate (hh : ContDiffAt ℝ n h x) (hk : 1 ≤ k) (hn : k < n) :
    HasDerivAt (fun t => localTerm k n (path h t) x) (iteratedFDeriv ℝ n h x) 0 := by
  have d : HasDerivAt
      (fun t => localTerm k n (path h t) x - iteratedFDeriv ℝ n (path h t) x) 0 0 := by
    simp_rw [path_chain hh]
    have eq := HasDerivAt.fun_sum (u := (univ : Finset (OrderedFinpartition n)))
      (A := fun c t => term x (outer k h x t) (path h t) c - term x id (path h t) c)
      (A' := fun _ => 0) (x := (0:ℝ)) (fun c _ => term_initial hh hk hn c)
    simpa only [sum_const_zero] using eq
  have e : HasDerivAt (fun t => iteratedFDeriv ℝ n (path h t) x) (iteratedFDeriv ℝ n h x) 0 := by
    simp_rw [path_derivative hh,id_higher (hk.trans_lt hn),zero_add]
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (iteratedFDeriv ℝ n h x)
  simpa only [sub_add_cancel,zero_add] using d.fun_add e

/-- This is the actual derivative of a jointly analytic chart on the ambient table space,
applied to the jet of any C^n field. -/
theorem chartTable_rate (hh : ContDiffAt ℝ n h x) (hk : 1 ≤ k) (hn : k < n) :
    fderiv ℝ (fun B : Table n E E => chartTable k n (x,B)) (jets n id x) (jets n h x) =
      iteratedFDeriv ℝ n h x := by
  have he : ContDiffAt ℝ ω (fun B : Table n E E => chartTable k n (x,B)) (jets n id x) :=
    (analytic_chartTable contDiffAt_id (id_invertible x) (hk.trans hn.le) k).comp₂
      (f₁ := fun _ => x) (f₂ := id) contDiffAt_const contDiffAt_id
  have hj : HasDerivAt (fun t => jets n (path h t) x) (jets n h x) 0 := by
    simp_rw [jets_path hh]
    simpa only [one_smul,zero_add,id_eq] using (hasDerivAt_const (0:ℝ) (jets n id x)).fun_add
      ((hasDerivAt_id (0:ℝ)).smul_const (jets n h x))
  have r := (he.differentiableAt le_top).hasFDerivAt.comp_hasDerivAt_of_eq 0 hj
    (by rw [path_zero])
  have hr := localTerm_rate hh hk hn
  simp_rw [chart_factor (path_smooth hh _) hk hn.le] at hr
  exact r.unique hr

#print axioms localTerm_id
#print axioms localTerm_rate
#print axioms chartTable_rate
end ADM.DiffJet
